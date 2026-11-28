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

theorem execSimple_fill {store : Store σ} {locals : List Val} {d v n : BitVec 32} {s : List Val}
    (h : d.toNat + n.toNat ≤ store.mem.size) :
    execSimple .memory_fill ⟨store, locals, .i32 n :: .i32 v :: .i32 d :: s⟩ =
      some (.ok ⟨{ store with mem := fillBytes store.mem d.toNat n.toNat (UInt8.ofNat v.toNat) },
        locals, s⟩) := by
  simp [execSimple, execMemory, popI32, show ¬ (d.toNat + n.toNat > store.mem.size) by omega]

attribute [wasm_step] execSimple execNumeric pop1 popI32 boolVal
  Res.ofOption_some Res.ok_bind Res.pure_eq
  List.getElem?_cons_zero List.getElem?_cons_succ List.length_cons List.length_nil
  List.set_cons_zero List.set_cons_succ List.nil_append
  decide_true decide_false if_true if_false ite_not Bool.false_eq_true Nat.add_zero
  UInt32.toBitVec_ofNat BitVec.toNat_ofNat BitVec.toNat_add readLE_one writeLE_one Width.bytes

/-- Side conditions of `wasm_step` lemmas: address bounds and the like. -/
macro "wdisch" : tactic =>
  `(tactic| ((try simp only [Width.bytes, BitVec.toNat_add, BitVec.toNat_ofNat,
      ByteArray.size_set!, Nat.reducePow]); omega))

/-- Execute the next non-control instruction of a `Runs` goal. -/
macro "wstep" : tactic => `(tactic| (apply Runs.step; (try simp (disch := wdisch) only [execSimple_store8_ofNat, execSimple_store8, execSimple_load8u, execSimple_fill]); simp (config := { failIfUnchanged := false }) (disch := wdisch) only [wasm_step, bind, pure, nat_mod_small, Nat.reduceLT, Nat.reduceAdd, Nat.reduceMod, Nat.reducePow]))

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

end Wasm
