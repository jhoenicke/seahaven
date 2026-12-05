import Wasm.Mono
import Wasm.MemLemmas
import Wasm.StepAttr

/-!
# Symbolic execution of straight-line code

Not part of the trusted specification.

`wstep` executes one non-control instruction at the head of a `Runs` goal:
it applies `Runs.step` and lets `simp` compute the next configuration.  The
simp set `wasm_step` holds the rewrite lemmas; values are kept as
`BitVec.ofNat 32 n` where possible, so that addresses become plain `Nat`
sums whose bounds `omega` can check (`wdisch`).

Memory instructions are rewritten by the generic lemmas `execSimple_load8u`,
`execSimple_store8*` rather than by unfolding `execMemory`: unfolding the store
case produces proof terms the kernel is very slow to check.
-/

namespace Wasm

variable {σ : Type}

/-- `BitVec.toNat_ofNat` at width 32, deliberately *not* a `rfl` lemma: simp
applies `rfl` lemmas by definitional unfolding, and the kernel then re-checks
that step by unfolding `%` on a symbolic numeral, which can take forever. -/
theorem toNat_ofNat32 (x : Nat) : (BitVec.ofNat 32 x).toNat = x % 2 ^ 32 := by
  rw [BitVec.toNat_ofNat]

/-- `Nat.add_zero`, likewise not a `rfl` lemma (the kernel's `Nat.add` fast
path would try to evaluate the other summand to a numeral). -/
theorem add_zero' (n : Nat) : n + 0 = n := by rw [Nat.add_zero]

theorem nat_mod_small {a n : Nat} (h : a < n) : a % n = a := Nat.mod_eq_of_lt h

theorem effAddr_of {mem : ByteArray} {base : BitVec 32} {m : MemArg} {w : Width}
    (h : base.toNat + m.offset + w.bytes ≤ mem.size) :
    effAddr mem base m w = some (base.toNat + m.offset) := by simp [effAddr, h]

/-! ## Numeric operators on `BitVec.ofNat` values -/

section
variable {n : Nat} (a b : BitVec n)
@[wasm_step] theorem binop_add : Num.binop .add a b = some (a + b) := rfl
@[wasm_step] theorem binop_sub : Num.binop .sub a b = some (a - b) := rfl
@[wasm_step] theorem binop_mul : Num.binop .mul a b = some (a * b) := rfl
@[wasm_step] theorem binop_and : Num.binop .and a b = some (a &&& b) := rfl
@[wasm_step] theorem binop_or : Num.binop .or a b = some (a ||| b) := rfl
@[wasm_step] theorem binop_xor : Num.binop .xor a b = some (a ^^^ b) := rfl
@[wasm_step] theorem binop_shl : Num.binop .shl a b = some (a <<< (b.toNat % n)) := rfl
@[wasm_step] theorem binop_shr_u : Num.binop .shr_u a b = some (a >>> (b.toNat % n)) := rfl
end

@[wasm_step] theorem binop_div_u_ofNat {a b : Nat} (hb : b ≠ 0) (hb' : b < 2 ^ 32) :
    Num.binop .div_u (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) =
      some (BitVec.ofNat 32 a / BitVec.ofNat 32 b) := by
  have : BitVec.ofNat 32 b ≠ 0 := by
    intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt hb'] at this; omega
  simp [Num.binop]; exact this

@[wasm_step] theorem relop_le_u_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Num.relop .le_u (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  simp [Num.relop, BitVec.ule, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

@[wasm_step] theorem relop_ne_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Num.relop .ne (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≠ b) := by
  simp only [Num.relop, bne, BEq.beq, decide_not]
  congr 1
  apply decide_eq_decide.2
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  · intro h; rw [h]

@[wasm_step] theorem ofNat_add_ofNat (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp

@[wasm_step] theorem ofNat_mul_ofNat (a b : Nat) :
    BitVec.ofNat 32 a * BitVec.ofNat 32 b = BitVec.ofNat 32 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp

@[wasm_step] theorem ofNat_udiv_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a / BitVec.ofNat 32 b = BitVec.ofNat 32 (a / b) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)]

@[wasm_step] theorem ofNat_sub_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b ≤ a) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 32)]
  omega

set_option maxRecDepth 100000 in
theorem and255_all : ∀ a, a < 256 → BitVec.ofNat 32 a &&& 255#32 = BitVec.ofNat 32 a := by
  decide

@[wasm_step] theorem ofNat_and255 {a : Nat} (h : a < 256) :
    BitVec.ofNat 32 a &&& 255#32 = BitVec.ofNat 32 a := and255_all a h

@[wasm_step] theorem sub_div10 (a : Nat) : a - a / 10 * 10 = a % 10 := by omega

@[wasm_step] theorem relop_eq_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Num.relop .eq (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a = b) := by
  have := relop_ne_ofNat ha hb
  simp only [Num.relop, bne] at this ⊢
  cases h : (BitVec.ofNat 32 a == BitVec.ofNat 32 b) <;> simp_all

@[wasm_step] theorem relop_ge_u_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Num.relop .ge_u (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (b ≤ a) := by
  simp [Num.relop, BitVec.ule, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

@[wasm_step] theorem relop_lt_u_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Num.relop .lt_u (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
  simp [Num.relop, BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

@[wasm_step] theorem relop_le_s_ofNat {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    Num.relop .le_s (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  simp only [Num.relop, BitVec.sle, decide_eq_decide, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
  rw [if_pos (by omega), if_pos (by omega)]
  omega

@[wasm_step] theorem eqz_ofNat {a : Nat} (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a == 0#32) = decide (a = 0) := by
  have := relop_eq_ofNat (a := a) (b := 0) ha (by decide)
  simpa [Num.relop] using this

@[wasm_step] theorem ofNat32_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  simp

/-- Storing the low byte of an `i32` sum or difference of bytes is `UInt8`
arithmetic. -/
@[wasm_step] theorem byte_sub_ofNat (x : UInt8) (n : Nat) :
    UInt8.ofNat (BitVec.ofNat 32 x.toNat - BitVec.ofNat 32 n).toNat = x - UInt8.ofNat n := by
  apply UInt8.toNat_inj.1
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, UInt8.toNat_ofNat', UInt8.toNat_sub]
  have := x.toNat_lt
  omega

@[wasm_step] theorem byte_add_ofNat (x : UInt8) (n : Nat) :
    UInt8.ofNat (x.toNat + n) = x + UInt8.ofNat n := by
  apply UInt8.toNat_inj.1
  simp only [UInt8.toNat_ofNat', UInt8.toNat_add]
  omega

@[wasm_step] theorem ofNat_shl_ofNat {a k : Nat} (h : a * 2 ^ k < 2 ^ 32) :
    BitVec.ofNat 32 a <<< k = BitVec.ofNat 32 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.two_pow_pos k)) h
  simp only [BitVec.toNat_shiftLeft, toNat_ofNat32, Nat.shiftLeft_eq, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt h]

@[wasm_step] theorem ofNat_shr_ofNat {a k : Nat} (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a >>> k = BitVec.ofNat 32 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, toNat_ofNat32, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt ha]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

@[wasm_step] theorem ofNat_and_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a &&& BitVec.ofNat 32 b = BitVec.ofNat 32 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, toNat_ofNat32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left ha)]

@[wasm_step] theorem ofNat_or_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a ||| BitVec.ofNat 32 b = BitVec.ofNat 32 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, toNat_ofNat32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]

@[wasm_step] theorem ofNat_eq_zero32 {a : Nat} (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a = 0#32) = (a = 0) := by
  apply propext; constructor
  · intro h; have := congrArg BitVec.toNat h; rw [toNat_ofNat32, Nat.mod_eq_of_lt ha] at this
    simpa using this
  · intro h; subst h; rfl

@[wasm_step] theorem byte_add_mod32 {x : UInt8} {n : Nat} (h : n < 2 ^ 31) :
    (x.toNat + n) % 4294967296 = x.toNat + n :=
  Nat.mod_eq_of_lt (by have := x.toNat_lt; omega)

@[wasm_step] theorem land_15 (x : Nat) : x &&& 15 = x % 16 :=
  Nat.and_two_pow_sub_one_eq_mod x 4

@[wasm_step] theorem land_255 (x : Nat) : x &&& 255 = x % 256 :=
  Nat.and_two_pow_sub_one_eq_mod x 8

@[wasm_step] theorem land_65535 (x : Nat) : x &&& 65535 = x % 65536 :=
  Nat.and_two_pow_sub_one_eq_mod x 16

@[wasm_step] theorem readLE4_mod (m : ByteArray) (a : Nat) : readLE m a 4 % 4294967296 = readLE m a 4 :=
  Nat.mod_eq_of_lt (by have := readLE_lt m a 4; simpa using this)

@[wasm_step] theorem readLE8_toNat (m : ByteArray) (a : Nat) :
    (BitVec.ofNat 64 (readLE m a 8)).toNat = readLE m a 8 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := readLE_lt m a 8; simpa using this)]

@[wasm_step] theorem array_set!_single {α} (a b : α) : (#[a].set! 0 b) = #[b] := rfl

/-- `select` on a comparison result. -/
@[wasm_step] theorem select_bool {α} (b : Bool) (x y : α) :
    (if (if b = true then (1 : BitVec 32) else 0) ≠ 0 then x else y) = if b = true then x else y := by
  cases b <;> simp

@[wasm_step] theorem select_bool' {α} (b : Bool) (x y : α) :
    (if (if b = true then (1 : BitVec 32) else 0) = 0 then x else y) = if b = true then y else x := by
  cases b <;> simp

/-! ## Memory instructions -/

theorem execSimple_store8 {store : Store σ} {locals : List Val} {v a : BitVec 32}
    {s : List Val} {al off : Nat} (h : a.toNat + off + 1 ≤ store.mem.size) :
    execSimple (.store .i32 .w8 ⟨al, off⟩) ⟨store, locals, .i32 v :: .i32 a :: s⟩ =
      some (.ok ⟨{ store with mem := store.mem.set! (a.toNat + off) (UInt8.ofNat v.toNat) },
        locals, s⟩) := by
  simp [execSimple, execMemory, pop1, popI32, effAddr, Width.bytes, h]

theorem execSimple_store8_ofNat {store : Store σ} {locals : List Val} {x n : Nat}
    {s : List Val} {al off : Nat} (hn : n < 2 ^ 32) (hx : x < 2 ^ 32)
    (h : n + off + 1 ≤ store.mem.size) :
    execSimple (.store .i32 .w8 ⟨al, off⟩)
        ⟨store, locals, .i32 (BitVec.ofNat 32 x) :: .i32 (BitVec.ofNat 32 n) :: s⟩ =
      some (.ok ⟨{ store with mem := store.mem.set! (n + off) (UInt8.ofNat x) }, locals, s⟩) := by
  rw [execSimple_store8 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact h)]
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hx]

theorem execSimple_load8u {store : Store σ} {locals : List Val} {a : BitVec 32}
    {s : List Val} {al off : Nat} (h : a.toNat + off + 1 ≤ store.mem.size) :
    execSimple (.load .i32 .w8 false ⟨al, off⟩) ⟨store, locals, .i32 a :: s⟩ =
      some (.ok ⟨store, locals,
        .i32 (BitVec.ofNat 32 (store.mem.get! (a.toNat + off)).toNat) :: s⟩) := by
  simp [execSimple, execMemory, popI32, effAddr, Width.bytes, h]

theorem execSimple_load32 {store : Store σ} {locals : List Val} {a : BitVec 32}
    {s : List Val} {al off : Nat} (h : a.toNat + off + 4 ≤ store.mem.size) :
    execSimple (.load .i32 .w32 false ⟨al, off⟩) ⟨store, locals, .i32 a :: s⟩ =
      some (.ok ⟨store, locals, .i32 (BitVec.ofNat 32 (readLE store.mem (a.toNat + off) 4)) :: s⟩) := by
  simp [execSimple, execMemory, popI32, effAddr, Width.bytes, h]

theorem execSimple_load16u {store : Store σ} {locals : List Val} {a : BitVec 32}
    {s : List Val} {al off : Nat} (h : a.toNat + off + 2 ≤ store.mem.size) :
    execSimple (.load .i32 .w16 false ⟨al, off⟩) ⟨store, locals, .i32 a :: s⟩ =
      some (.ok ⟨store, locals, .i32 (BitVec.ofNat 32 (readLE store.mem (a.toNat + off) 2)) :: s⟩) := by
  simp [execSimple, execMemory, popI32, effAddr, Width.bytes, h]

theorem execSimple_store32 {store : Store σ} {locals : List Val} {v a : BitVec 32}
    {s : List Val} {al off : Nat} (h : a.toNat + off + 4 ≤ store.mem.size) :
    execSimple (.store .i32 .w32 ⟨al, off⟩) ⟨store, locals, .i32 v :: .i32 a :: s⟩ =
      some (.ok ⟨{ store with mem := writeLE store.mem (a.toNat + off) 4 v.toNat }, locals, s⟩) := by
  simp [execSimple, execMemory, pop1, popI32, effAddr, Width.bytes, h]

theorem execSimple_store16 {store : Store σ} {locals : List Val} {v a : BitVec 32}
    {s : List Val} {al off : Nat} (h : a.toNat + off + 2 ≤ store.mem.size) :
    execSimple (.store .i32 .w16 ⟨al, off⟩) ⟨store, locals, .i32 v :: .i32 a :: s⟩ =
      some (.ok ⟨{ store with mem := writeLE store.mem (a.toNat + off) 2 v.toNat }, locals, s⟩) := by
  simp [execSimple, execMemory, pop1, popI32, effAddr, Width.bytes, h]

theorem execSimple_load64 {store : Store σ} {locals : List Val} {a : BitVec 32}
    {s : List Val} {al off : Nat} (h : a.toNat + off + 8 ≤ store.mem.size) :
    execSimple (.load .i64 .w64 false ⟨al, off⟩) ⟨store, locals, .i32 a :: s⟩ =
      some (.ok ⟨store, locals, .i64 (BitVec.ofNat 64 (readLE store.mem (a.toNat + off) 8)) :: s⟩) := by
  simp [execSimple, execMemory, popI32, effAddr, Width.bytes, h]

theorem execSimple_store64 {store : Store σ} {locals : List Val} {v : BitVec 64} {a : BitVec 32}
    {s : List Val} {al off : Nat} (h : a.toNat + off + 8 ≤ store.mem.size) :
    execSimple (.store .i64 .w64 ⟨al, off⟩) ⟨store, locals, .i64 v :: .i32 a :: s⟩ =
      some (.ok ⟨{ store with mem := writeLE store.mem (a.toNat + off) 8 v.toNat }, locals, s⟩) := by
  simp [execSimple, execMemory, pop1, popI32, effAddr, Width.bytes, h]

theorem execSimple_global_get {store : Store σ} {locals : List Val} {s : List Val} {x : Nat} {v : Val}
    (h : store.globals[x]? = some v) :
    execSimple (.global_get x) ⟨store, locals, s⟩ = some (.ok ⟨store, locals, v :: s⟩) := by
  simp [execSimple, h]

theorem execSimple_global_set {store : Store σ} {locals : List Val} {s : List Val} {x : Nat} {v : Val}
    (h : x < store.globals.size) :
    execSimple (.global_set x) ⟨store, locals, v :: s⟩ =
      some (.ok ⟨{ store with globals := store.globals.set! x v }, locals, s⟩) := by
  simp [execSimple, pop1, h]

theorem execSimple_fill {store : Store σ} {locals : List Val} {d v n : BitVec 32} {s : List Val}
    (h : d.toNat + n.toNat ≤ store.mem.size) :
    execSimple .memory_fill ⟨store, locals, .i32 n :: .i32 v :: .i32 d :: s⟩ =
      some (.ok ⟨{ store with mem := fillBytes store.mem d.toNat n.toNat (UInt8.ofNat v.toNat) },
        locals, s⟩) := by
  simp [execSimple, execMemory, popI32, show ¬ (d.toNat + n.toNat > store.mem.size) by omega]

attribute [wasm_step] ByteArray.get!_set!_ne writeLE_get!_outside readLE_writeLE_disjoint readLE_set!_out ByteArray.size_set! writeLE_size
attribute [wasm_step] execSimple execNumeric pop1 popI32 boolVal
  Res.ofOption_some Res.ok_bind Res.pure_eq
  List.getElem?_cons_zero List.getElem?_cons_succ List.length_cons List.length_nil
  List.set_cons_zero List.set_cons_succ List.nil_append List.take_zero List.drop_zero List.append_nil
  decide_true decide_false if_true if_false ite_not Bool.false_eq_true add_zero'
  UInt32.toBitVec_ofNat UInt32.toBitVec_ofNat' toNat_ofNat32 BitVec.toNat_add readLE_one writeLE_one Width.bytes

/-- Side conditions of `wasm_step` lemmas: address bounds and the like. -/
theorem byte_lt_of_le {x : UInt8} {b : Nat} (h : 256 ≤ b) : x.toNat < b :=
  Nat.lt_of_lt_of_le x.toNat_lt h

macro "wdisch" : tactic =>
  `(tactic| first
    | ((try simp only [Width.bytes, BitVec.toNat_add, toNat_ofNat32, ByteArray.size_set!,
        writeLE_size, Nat.reducePow, List.length_set]) <;> omega)
    | (with_reducible apply byte_lt_of_le; decide))

/-- Execute the next non-control instruction of a `Runs` goal. -/
macro "wstep" : tactic => `(tactic| (apply Runs.step; (try simp (disch := wdisch) only [execSimple_store8_ofNat, execSimple_store8, execSimple_load8u, execSimple_fill, execSimple_load32, execSimple_load16u, execSimple_store32, execSimple_store16, execSimple_load64, execSimple_store64]); simp (config := { failIfUnchanged := false }) (disch := wdisch) only [wasm_step, bind, pure, nat_mod_small, Nat.reduceLT, Nat.reduceAdd, Nat.reduceMod, Nat.reducePow]))

/-- `wstep` with extra simp facts (for instance about a symbolic locals list). -/
syntax "wstep" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| wstep [$hs,*]) => `(tactic| (apply Runs.step; (try simp (disch := wdisch) only [execSimple_store8_ofNat, execSimple_store8, execSimple_load8u, execSimple_fill, execSimple_load32, execSimple_load16u, execSimple_store32, execSimple_store16, execSimple_load64, execSimple_store64, $hs,*]); simp (config := { failIfUnchanged := false }) (disch := wdisch) only [wasm_step, bind, pure, nat_mod_small, Nat.reduceLT, Nat.reduceAdd, Nat.reduceMod, Nat.reducePow, $hs,*]))

/-! ## Control flow in sequences -/

variable {env : Env σ}

theorem Runs.if_then {thn els is : List Instr} {c : Cfg σ} {v : BitVec 32} {s : List Val}
    {c1 : Cfg σ} {r} (hs : c.stack = .i32 v :: s) (hv : v ≠ 0)
    (h : Runs env thn { c with stack := [] } (.normal, c1))
    (hr : Runs env is { c1 with stack := c1.stack ++ s } r) :
    Runs env (.if_ .empty thn els :: is) c r := by
  refine Runs.cons ?_ hr
  have := RunsI.if_ (env := env) (bt := .empty) (thn := thn) (els := els) hs
    (RunsI.block (np := 0) (nr := 0) rfl (by rw [if_pos hv]; exact h))
  simpa using this

theorem Runs.if_else {thn els is : List Instr} {c : Cfg σ} {s : List Val} {c1 : Cfg σ} {r}
    (hs : c.stack = .i32 0 :: s)
    (h : Runs env els { c with stack := [] } (.normal, c1))
    (hr : Runs env is { c1 with stack := c1.stack ++ s } r) :
    Runs env (.if_ .empty thn els :: is) c r := by
  refine Runs.cons ?_ hr
  have := RunsI.if_ (env := env) (bt := .empty) (thn := thn) (els := els) hs
    (RunsI.block (np := 0) (nr := 0) rfl (by rw [if_neg (by simp)]; exact h))
  simpa using this

/-- A final `br_if` on a boolean computed by a comparison. -/
theorem Runs.br_if_bool {l : Nat} {c : Cfg σ} {b : Bool}
    (hs : c.stack = [.i32 (if b = true then 1 else 0)]) :
    Runs env [.br_if l] c (if b then .br l else .normal, { c with stack := [] }) := by
  refine ⟨2, ?_⟩
  cases b <;> simp [execList, execInstr, hs, popI32] <;> rfl

/-- The continuation after a block (or an `if` arm) that ended with signal
`sig` in `c1`, the block's label having result arity `nr` and the values
`outer` below it. -/
def afterBlock (env : Env σ) (is : List Instr) (nr : Nat) (outer : List Val) (sig : Signal)
    (c1 : Cfg σ) (r : Signal × Cfg σ) : Prop :=
  match sig with
  | .normal => Runs env is { c1 with stack := c1.stack ++ outer } r
  | .br 0 => Runs env is { c1 with stack := c1.stack.take nr ++ outer } r
  | .br (k + 1) => r = (.br k, { c1 with stack := c1.stack ++ outer })
  | .ret => r = (.ret, { c1 with stack := c1.stack ++ outer })

theorem Runs.block_head {bt body is c sig c1 np nr r}
    (har : env.module.blockArity bt = (np, nr))
    (h : Runs env body { c with stack := c.stack.take np } (sig, c1))
    (hr : afterBlock env is nr (c.stack.drop np) sig c1 r) :
    Runs env (.block bt body :: is) c r := by
  have hb := RunsI.block (env := env) har h
  rcases sig with _ | (_ | k) | _
  · exact Runs.cons hb hr
  · exact Runs.cons hb hr
  · simp only [afterBlock] at hr; subst hr; exact Runs.cons_abrupt hb (by simp)
  · simp only [afterBlock] at hr; subst hr; exact Runs.cons_abrupt hb (by simp)

theorem Runs.if_head_then {bt thn els is c v s sig c1 np nr r}
    (har : env.module.blockArity bt = (np, nr))
    (hs : c.stack = .i32 v :: s) (hv : v ≠ 0)
    (h : Runs env thn { c with stack := s.take np } (sig, c1))
    (hr : afterBlock env is nr (s.drop np) sig c1 r) :
    Runs env (.if_ bt thn els :: is) c r := by
  have hb := RunsI.if_ (env := env) (thn := thn) (els := els) hs
    (RunsI.block (c := { c with stack := s }) har (by rw [if_pos hv]; exact h))
  rcases sig with _ | (_ | k) | _
  · exact Runs.cons hb hr
  · exact Runs.cons hb hr
  · simp only [afterBlock] at hr; subst hr; exact Runs.cons_abrupt hb (by simp)
  · simp only [afterBlock] at hr; subst hr; exact Runs.cons_abrupt hb (by simp)

theorem Runs.if_head_else {bt thn els is c s sig c1 np nr r}
    (har : env.module.blockArity bt = (np, nr))
    (hs : c.stack = .i32 0 :: s)
    (h : Runs env els { c with stack := s.take np } (sig, c1))
    (hr : afterBlock env is nr (s.drop np) sig c1 r) :
    Runs env (.if_ bt thn els :: is) c r := by
  have hb := RunsI.if_ (env := env) (thn := thn) (els := els) hs
    (RunsI.block (c := { c with stack := s }) har (by rw [if_neg (by simp)]; exact h))
  rcases sig with _ | (_ | k) | _
  · exact Runs.cons hb hr
  · exact Runs.cons hb hr
  · simp only [afterBlock] at hr; subst hr; exact Runs.cons_abrupt hb (by simp)
  · simp only [afterBlock] at hr; subst hr; exact Runs.cons_abrupt hb (by simp)

/-- A `br` ends the sequence. -/
theorem Runs.br_head {l is} (c : Cfg σ) : Runs env (.br l :: is) c (.br l, c) :=
  Runs.cons_abrupt (RunsI.br l c) (by simp)

/-- A `br_if` whose condition holds ends the sequence. -/
theorem Runs.br_if_taken {l is c v s} (hs : c.stack = .i32 v :: s) (hv : v ≠ 0) :
    Runs env (.br_if l :: is) c (.br l, { c with stack := s }) := by
  have := RunsI.br_if (env := env) (l := l) hs
  rw [if_pos hv] at this
  exact Runs.cons_abrupt this (by simp)

/-- A `br_if` whose condition fails falls through. -/
theorem Runs.br_if_not {l is c s r} (hs : c.stack = .i32 0 :: s)
    (h : Runs env is { c with stack := s } r) : Runs env (.br_if l :: is) c r := by
  have := RunsI.br_if (env := env) (l := l) hs
  rw [if_neg (by simp)] at this
  exact Runs.cons this h

end Wasm
