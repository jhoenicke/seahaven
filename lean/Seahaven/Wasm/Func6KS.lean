import Seahaven.Wasm.Func6Entry
import Seahaven.ComputeKingSpaces

/-!
# Func 6: the inlined `computeKingSpaces`

`.loop f6ksBody` is the outer `for i < numBits` loop of `computeKingSpaces`, compiled as
a do-while (`numBits ≥ 1` for every closure info).  One iteration:

* `ksHead`, `ksSuit0`, `ksSuit k off` (three times): the effective space of
  configuration `kb = grlex2bits[shiftValue + i]` into local 3, the refund of suit `s`
  subtracted when bit `s` of `kb` is clear;
* `.block ksFill`: OR `1 << i` into `possibleKings[c]` (frame bytes `F+40+c`) for
  `c ≤ 4 - space`, the `while` loop unrolled by four after a `(1 - space) & 3` prelude;
* `ksTail`: `i += 1`, loop while `i ≠ numBits`.

Locals: 0 = `P`, 2 = `F`, 4 = `usedSpace`, 8 = `i`, 10 = `numBits`,
11 = `1344 + shiftValue` (`&grlex2bits[shiftValue]`), 13 = `usedSpace - 13`,
19 = `P + 28` (`&kings[0]`).
-/

namespace Wasm.Func6KS

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry

def ksHead : List Instr :=
  [.local_get 4, .local_set 3, .local_get 8, .local_get 11, .binop .i32 .add,
   .load .i32 .w8 false ⟨0, 0⟩, .local_tee 1]

def ksSuit0 : List Instr :=
  [.i32_const 1, .binop .i32 .and, .eqz .i32,
   .if_ .empty [.local_get 13, .local_get 19, .load .i32 .w8 false ⟨0, 0⟩, .i32_const 15,
     .binop .i32 .and, .binop .i32 .add, .local_set 3] []]

def ksSuit (k off : Nat) : List Instr :=
  [.local_get 1, .i32_const (UInt32.ofNat k), .binop .i32 .and, .eqz .i32,
   .if_ .empty [.local_get 3, .local_get 0, .load .i32 .w8 false ⟨0, off⟩, .i32_const 15,
     .binop .i32 .and, .binop .i32 .add, .i32_const 13, .binop .i32 .sub, .local_set 3] []]

def fillLoop1 : List Instr :=
  [.local_get 2, .local_get 1, .binop .i32 .sub, .local_tee 5, .i32_const 44, .binop .i32 .add,
   .local_get 5, .load .i32 .w8 false ⟨0, 44⟩, .local_get 14, .binop .i32 .or,
   .store .i32 .w8 ⟨0, 0⟩, .local_get 1, .i32_const 1, .binop .i32 .add, .local_set 1,
   .local_get 6, .i32_const 1, .binop .i32 .add, .local_tee 6, .local_get 7, .rel .i32 .ne,
   .br_if 0]

def fillLoop4 : List Instr :=
  [.local_get 2, .i32_const 40, .binop .i32 .add, .local_get 1, .binop .i32 .sub, .local_tee 3,
   .i32_const 4, .binop .i32 .add, .local_get 3, .load .i32 .w8 false ⟨0, 4⟩, .local_get 14,
   .binop .i32 .or, .store .i32 .w8 ⟨0, 0⟩,
   .local_get 3, .local_get 3, .load .i32 .w8 false ⟨0, 3⟩, .local_get 14, .binop .i32 .or,
   .store .i32 .w8 ⟨0, 3⟩,
   .local_get 3, .local_get 3, .load .i32 .w8 false ⟨0, 2⟩, .local_get 14, .binop .i32 .or,
   .store .i32 .w8 ⟨0, 2⟩,
   .local_get 3, .local_get 3, .load .i32 .w8 false ⟨0, 1⟩, .local_get 14, .binop .i32 .or,
   .store .i32 .w8 ⟨0, 1⟩,
   .local_get 1, .i32_const 4, .binop .i32 .add, .local_tee 1, .i32_const 5, .rel .i32 .ne,
   .br_if 0]

def ksFill : List Instr :=
  [.local_get 3, .i32_const 5, .rel .i32 .ge_s, .br_if 0, .i32_const 1, .local_get 8,
   .binop .i32 .shl, .local_set 14, .i32_const 0, .local_set 6, .i32_const 1, .local_get 3,
   .local_tee 1, .binop .i32 .sub, .i32_const 3, .binop .i32 .and, .local_tee 7,
   .if_ .empty [.loop .empty fillLoop1] [],
   .local_get 3, .i32_const 2, .binop .i32 .sub, .i32_const 3, .rel .i32 .lt_u, .br_if 0,
   .loop .empty fillLoop4]

def ksTail : List Instr :=
  [.local_get 8, .i32_const 1, .binop .i32 .add, .local_tee 8, .local_get 10, .rel .i32 .ne,
   .br_if 0]

set_option maxRecDepth 10000 in
theorem f6ksBody_eq : f6ksBody =
    ksHead ++ ksSuit0 ++ ksSuit 2 29 ++ ksSuit 4 30 ++ ksSuit 8 31 ++ [.block .empty ksFill] ++
      ksTail := rfl

/-! ## The effective space -/

theorem ofInt_step (x : Int) (V : Nat) :
    BitVec.ofInt 32 x + BitVec.ofNat 32 V - 13#32 = BitVec.ofInt 32 (x + V - 13) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem ofNat_step0 (us V : Nat) :
    BitVec.ofNat 32 us - 13#32 + BitVec.ofNat 32 V = BitVec.ofInt 32 (us + V - 13) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem suit_sim {σ} (env : Env σ) (st : Store σ) (k off P kb : Nat) (x : Int) (ls : List Val)
    (rest : List Instr) (r : Signal × Cfg σ) (hk : k < 256) (hkb : kb < 256)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl1 : ls[1]? = some (.i32 (BitVec.ofNat 32 kb))) (hl3 : ls[3]? = some (.i32 (BitVec.ofInt 32 x)))
    (hP : P + off + 1 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (h : Runs env rest ⟨st, if kb &&& k = 0 then
        ls.set 3 (.i32 (BitVec.ofInt 32 (x + ((st.mem.get! (P + off)).toNat % 16 : Nat) - 13))) else ls, []⟩ r) :
    Runs env (ksSuit k off ++ rest) ⟨st, ls, []⟩ r := by
  simp only [ksSuit, List.cons_append, List.nil_append]
  wstep [hl1, hlen]
  wstep
  wstep
  wstep
  by_cases hz : kb &&& k = 0
  · rw [if_pos hz] at h
    apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl) (by simp [hz]) (by decide)
    · wstep [hl3, hlen]
      wstep [hl0, hlen]
      wstep
      wstep
      wstep
      wstep
      wstep
      wstep
      wstep [hlen]
      rw [ofInt_step]
      exact Runs.nil _
    · simp only [afterBlock, List.drop_zero, List.append_nil]
      exact h
  · rw [if_neg hz] at h
    have hne : ¬BitVec.ofNat 32 kb &&& BitVec.ofNat 32 k = 0#32 := by
      rw [ofNat_and_ofNat (by omega) (by omega)]
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [toNat_ofNat32, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left (by omega))] at this
      exact hz this
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp [hne]) (Runs.nil _)
    simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
    exact h

theorem head_sim {σ} (env : Env σ) (st : Store σ) (P i sv us kb : Nat) (ls : List Val)
    (rest : List Instr) (r : Signal × Cfg σ) (hus : us < 256) (hi : i < 16) (hsv : sv < 16)
    (hlen : ls.length = 35) (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 us)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 i)))
    (hl11 : ls[11]? = some (.i32 (BitVec.ofNat 32 (1344 + sv))))
    (hl13 : ls[13]? = some (.i32 (BitVec.ofNat 32 us - 13#32)))
    (hl19 : ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))))
    (hkb : (st.mem.get! (i + (1344 + sv))).toNat = kb)
    (hP : P + 36 ≤ st.mem.size) (hbig : 2098812 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (h : Runs env rest ⟨st, ((ls.set 3 (.i32 (BitVec.ofNat 32 us))).set 1 (.i32 (BitVec.ofNat 32 kb))).set 3
        (.i32 (BitVec.ofInt 32 (us - (if kb &&& 1 = 0 then 13 - ((st.mem.get! (P + 28)).toNat % 16 : Nat) else 0 : Int)))), []⟩ r) :
    Runs env (ksHead ++ ksSuit0 ++ rest) ⟨st, ls, []⟩ r := by
  simp only [ksHead, ksSuit0, List.cons_append, List.nil_append]
  wstep [hl4, hlen, List.length_set]
  wstep [hlen, List.length_set]
  wstep [hl8, hlen, List.getElem?_set, List.length_set]
  wstep [hl11, hlen, List.getElem?_set, List.length_set]
  wstep
  wstep
  rw [hkb]
  have hkb' : kb < 256 := by rw [← hkb]; exact UInt8.toNat_lt _
  wstep [hlen, List.length_set]
  wstep
  wstep
  wstep
  by_cases hz : kb &&& 1 = 0
  · rw [if_pos hz, show ((us : Int) - (13 - (((st.mem.get! (P + 28)).toNat % 16 : Nat) : Int))) =
        (us + ((st.mem.get! (P + 28)).toNat % 16 : Nat) - 13 : Int) by omega] at h
    apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl) (by simp [hz]) (by decide)
    · wstep [hl13, hlen, List.getElem?_set, List.length_set]
      wstep [hl19, hlen, List.getElem?_set, List.length_set]
      wstep
      wstep
      wstep
      wstep
      wstep [hlen, List.length_set]
      rw [ofNat_step0]
      exact Runs.nil _
    · simp only [afterBlock, List.drop_zero, List.append_nil]
      exact h
  · rw [if_neg hz] at h
    have hne : ¬BitVec.ofNat 32 (kb % 2) = 0#32 := by
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.and_one_is_mod] at hz
      omega
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp; exact hne) (Runs.nil _)
    simp only [afterBlock, List.drop_zero, List.append_nil]
    have hv : BitVec.ofInt 32 ((us : Int) - 0) = BitVec.ofNat 32 us := by simp
    have hl : ((ls.set 3 (Val.i32 (BitVec.ofNat 32 us))).set 1 (Val.i32 (BitVec.ofNat 32 kb))).set 3
        (Val.i32 (BitVec.ofNat 32 us)) = (ls.set 3 (Val.i32 (BitVec.ofNat 32 us))).set 1 (Val.i32 (BitVec.ofNat 32 kb)) := by
      apply List.ext_getElem?
      intro n
      simp only [List.getElem?_set, List.length_set]
      split_ifs <;> first | rfl | omega
    rw [hv, hl] at h
    exact h

/-! ## The fill -/

theorem shl1 {i : Nat} (hi : i < 32) : (1#32 : BitVec 32) <<< i = BitVec.ofNat 32 (2 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

syntax "kstep" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| kstep [$hs,*]) => `(tactic| wstep [List.getElem?_set, List.length_set, BitVec.reduceSub,
      BitVec.reduceAnd, BitVec.reduceAdd, Nat.reduceAnd, Num.relop, Nat.reduceEqDiff, reduceIte, shl1, BitVec.reduceSLE, BitVec.reduceULT, BitVec.reduceSLT, BitVec.reduceULE, BitVec.reduceOfNat, BitVec.sub_zero, $hs,*])

theorem loop_exit0 {σ} {env : Env σ} {body : List Instr} {st st' : Store σ} {ls ls' : List Val}
    {rest : List Instr} {r : Signal × Cfg σ}
    (h : Runs env body ⟨st, ls, []⟩ (.normal, ⟨st', ls', []⟩)) (hr : Runs env rest ⟨st', ls', []⟩ r) :
    Runs env (.loop .empty body :: rest) ⟨st, ls, []⟩ r :=
  Runs.cons (RunsI.of_eq (RunsI.loop_exit (c := ⟨st, ls, []⟩) (np := 0) (nr := 0) rfl h) rfl) hr

theorem runs_cons_inv {σ} {env : Env σ} {i is c r} (h : Runs env (i :: is) c r) :
    ∃ s1 c1, RunsI env i c (s1, c1) ∧ ((s1 = .normal ∧ Runs env is c1 r) ∨ (s1 ≠ .normal ∧ r = (s1, c1))) := by
  obtain ⟨f, hf⟩ := h
  cases f with
  | zero => simp [execList] at hf
  | succ f =>
    simp only [execList] at hf
    obtain ⟨⟨s1, c1⟩, h1, h2⟩ := Res.bind_eq_ok.1 hf
    refine ⟨s1, c1, ⟨f, h1⟩, ?_⟩
    cases s1 with
    | normal => exact Or.inl ⟨rfl, f, h2⟩
    | br l => exact Or.inr ⟨by simp, by simpa using h2.symm⟩
    | ret => exact Or.inr ⟨by simp, by simpa using h2.symm⟩

theorem loop_again0 {σ} {env : Env σ} {body : List Instr} {st st' : Store σ} {ls ls' : List Val}
    {rest : List Instr} {r : Signal × Cfg σ}
    (h : Runs env body ⟨st, ls, []⟩ (.br 0, ⟨st', ls', []⟩))
    (hr : Runs env (.loop .empty body :: rest) ⟨st', ls', []⟩ r) :
    Runs env (.loop .empty body :: rest) ⟨st, ls, []⟩ r := by
  obtain ⟨s1, c1, h1, h2⟩ := runs_cons_inv hr
  have hl : RunsI env (.loop .empty body) ⟨st, ls, []⟩ (s1, c1) :=
    RunsI.loop_again (c := ⟨st, ls, []⟩) (np := 0) (nr := 0) rfl h h1
  rcases h2 with ⟨rfl, h2⟩ | ⟨hne, rfl⟩
  · exact Runs.cons hl h2
  · exact Runs.cons_abrupt hl hne

/-- What the fill writes into a `possibleKings` byte: `b ||| 1 << i`, as the code computes it. -/
def orByte (b : UInt8) (i : Nat) : UInt8 :=
  UInt8.ofNat (BitVec.ofNat 32 b.toNat ||| BitVec.ofNat 32 (2 ^ i)).toNat

theorem sub_add_lit {F b c : Nat} (h1 : b ≤ F) (h2 : b ≤ c) : F - b + c = F + (c - b) := by omega

/-- What the fill leaves: `possibleKings[c] |= 1 << i` for `c ≤ 4 - x`, nothing else in memory,
and only the scratch locals 1, 3, 5, 6, 7, 14 changed. -/
def FillR {σ} (env : Env σ) (st : Store σ) (F i : Nat) (x : Int) (ls : List Val) : Prop :=
  ∃ (M' : ByteArray) (ls' : List Val),
    Runs env [.block .empty ksFill] ⟨st, ls, []⟩ (.normal, ⟨{ st with mem := M' }, ls', []⟩) ∧
    M'.size = st.mem.size ∧
    (∀ c, c < 6 → M'.get! (F + 40 + c) =
      if (c : Int) ≤ 4 - x then orByte (st.mem.get! (F + 40 + c)) i else st.mem.get! (F + 40 + c)) ∧
    (∀ a, a < F + 40 ∨ F + 46 ≤ a → M'.get! a = st.mem.get! a) ∧
    ls'.length = 35 ∧
    (∀ k, k ≠ 1 → k ≠ 3 → k ≠ 5 → k ≠ 6 → k ≠ 7 → k ≠ 14 → ls'[k]? = ls[k]?)

theorem sub_m1 {F : Nat} (h : F + 1 < 2 ^ 32) :
    BitVec.ofNat 32 F - 4294967295#32 = BitVec.ofNat 32 (F + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

theorem fill_m1 {σ} (env : Env σ) (st : Store σ) (F i : Nat) (ls : List Val) 
    (hi : i < 8) (hlen : ls.length = 35)
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 i)))
    (hF : F + 48 ≤ st.mem.size) (hF0 : 48 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hl3 : ls[3]? = some (.i32 (BitVec.ofInt 32 (-1))))
    : FillR env st F i (-1) ls := by
  have h3 : BitVec.ofInt 32 (-1) = 4294967295#32 := by decide
  rw [h3] at hl3
  refine ⟨?mem, ?locs, ?run, ?_, ?_, ?_, ?_, ?_⟩
  case run =>
    apply Runs.block_head (np := 0) (nr := 0) (by rfl)
    · simp only [ksFill]
      kstep [hl3, hlen]
      kstep [hlen]
      kstep [hlen]
      apply Runs.br_if_not (s := []) (by simp)
      iterate 4 kstep [hl8, hlen]
      iterate 9 kstep [hl3, hlen]
      apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 2#32) (by rfl) rfl (by decide)
      · apply loop_again0
        · simp only [fillLoop1]
          iterate 21 kstep [hl2, hlen, sub_m1]
          exact Runs.br_if_taken (s := []) rfl (by decide)
        apply loop_exit0
        · simp only [fillLoop1]
          iterate 21 kstep [hl2, hlen, sub_m1]
          exact Runs.br_if_not (s := []) rfl (Runs.nil _)
        exact Runs.nil _
      · simp only [afterBlock, List.drop_zero, List.append_nil]
        iterate 5 kstep [hl3, hlen]
        apply Runs.br_if_not (s := []) rfl
        apply loop_exit0
        · simp only [fillLoop4]
          iterate 37 kstep [hl2, hlen]
          exact Runs.br_if_not (s := []) rfl (Runs.nil _)
        exact Runs.nil _
    · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
      exact Runs.nil _
  · simp [ByteArray.size_set!]
  · intro c hc
    interval_cases c <;>
      simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, ByteArray.get!_set!_same, sub_m1] <;> simp [orByte]
  · intro a ha
    simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, sub_m1]
  · simp [hlen]
  · intro k h1 h3 h5 h6 h7 h14
    simp [List.getElem?_set, h1, h3, h5, h6, h7, h14, Ne.symm h1, Ne.symm h3, Ne.symm h5, Ne.symm h6,
      Ne.symm h7, Ne.symm h14]

theorem fill_0 {σ} (env : Env σ) (st : Store σ) (F i : Nat) (ls : List Val) 
    (hi : i < 8) (hlen : ls.length = 35)
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 i)))
    (hF : F + 48 ≤ st.mem.size) (hF0 : 48 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hl3 : ls[3]? = some (.i32 (BitVec.ofInt 32 (0))))
    : FillR env st F i (0) ls := by
  have h3 : BitVec.ofInt 32 (0) = 0#32 := by decide
  rw [h3] at hl3
  refine ⟨?mem, ?locs, ?run, ?_, ?_, ?_, ?_, ?_⟩
  case run =>
    apply Runs.block_head (np := 0) (nr := 0) (by rfl)
    · simp only [ksFill]
      kstep [hl3, hlen]
      kstep [hlen]
      kstep [hlen]
      apply Runs.br_if_not (s := []) (by simp)
      iterate 4 kstep [hl8, hlen]
      iterate 9 kstep [hl3, hlen]
      apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl) rfl (by decide)
      · apply loop_exit0
        · simp only [fillLoop1]
          iterate 21 kstep [hl2, hlen, sub_m1]
          exact Runs.br_if_not (s := []) rfl (Runs.nil _)
        exact Runs.nil _
      · simp only [afterBlock, List.drop_zero, List.append_nil]
        iterate 5 kstep [hl3, hlen]
        apply Runs.br_if_not (s := []) rfl
        apply loop_exit0
        · simp only [fillLoop4]
          iterate 37 kstep [hl2, hlen]
          exact Runs.br_if_not (s := []) rfl (Runs.nil _)
        exact Runs.nil _
    · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
      exact Runs.nil _
  · simp [ByteArray.size_set!]
  · intro c hc
    interval_cases c <;>
      simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, ByteArray.get!_set!_same, sub_m1] <;> simp [orByte]
  · intro a ha
    simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, sub_m1]
  · simp [hlen]
  · intro k h1 h3 h5 h6 h7 h14
    simp [List.getElem?_set, h1, h3, h5, h6, h7, h14, Ne.symm h1, Ne.symm h3, Ne.symm h5, Ne.symm h6,
      Ne.symm h7, Ne.symm h14]

theorem fill_1 {σ} (env : Env σ) (st : Store σ) (F i : Nat) (ls : List Val) 
    (hi : i < 8) (hlen : ls.length = 35)
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 i)))
    (hF : F + 48 ≤ st.mem.size) (hF0 : 48 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hl3 : ls[3]? = some (.i32 (BitVec.ofInt 32 (1))))
    : FillR env st F i (1) ls := by
  have h3 : BitVec.ofInt 32 (1) = 1#32 := by decide
  rw [h3] at hl3
  refine ⟨?mem, ?locs, ?run, ?_, ?_, ?_, ?_, ?_⟩
  case run =>
    apply Runs.block_head (np := 0) (nr := 0) (by rfl)
    · simp only [ksFill]
      kstep [hl3, hlen]
      kstep [hlen]
      kstep [hlen]
      apply Runs.br_if_not (s := []) (by simp)
      iterate 4 kstep [hl8, hlen]
      iterate 9 kstep [hl3, hlen]
      apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
      · simp only [afterBlock, List.drop_zero, List.append_nil]
        iterate 5 kstep [hl3, hlen]
        apply Runs.br_if_not (s := []) rfl
        apply loop_exit0
        · simp only [fillLoop4]
          iterate 37 kstep [hl2, hlen]
          exact Runs.br_if_not (s := []) rfl (Runs.nil _)
        exact Runs.nil _
    · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
      exact Runs.nil _
  · simp [ByteArray.size_set!]
  · intro c hc
    interval_cases c <;>
      simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, ByteArray.get!_set!_same, sub_m1] <;> simp [orByte]
  · intro a ha
    simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, sub_m1]
  · simp [hlen]
  · intro k h1 h3 h5 h6 h7 h14
    simp [List.getElem?_set, h1, h3, h5, h6, h7, h14, Ne.symm h1, Ne.symm h3, Ne.symm h5, Ne.symm h6,
      Ne.symm h7, Ne.symm h14]

theorem fill_2 {σ} (env : Env σ) (st : Store σ) (F i : Nat) (ls : List Val) 
    (hi : i < 8) (hlen : ls.length = 35)
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 i)))
    (hF : F + 48 ≤ st.mem.size) (hF0 : 48 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hl3 : ls[3]? = some (.i32 (BitVec.ofInt 32 (2))))
    : FillR env st F i (2) ls := by
  have h3 : BitVec.ofInt 32 (2) = 2#32 := by decide
  rw [h3] at hl3
  refine ⟨?mem, ?locs, ?run, ?_, ?_, ?_, ?_, ?_⟩
  case run =>
    apply Runs.block_head (np := 0) (nr := 0) (by rfl)
    · simp only [ksFill]
      kstep [hl3, hlen]
      kstep [hlen]
      kstep [hlen]
      apply Runs.br_if_not (s := []) (by simp)
      iterate 4 kstep [hl8, hlen]
      iterate 9 kstep [hl3, hlen]
      apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 3#32) (by rfl) rfl (by decide)
      · apply loop_again0
        · simp only [fillLoop1]
          iterate 21 kstep [hl2, hlen, sub_m1]
          exact Runs.br_if_taken (s := []) rfl (by decide)
        apply loop_again0
        · simp only [fillLoop1]
          iterate 21 kstep [hl2, hlen, sub_m1]
          exact Runs.br_if_taken (s := []) rfl (by decide)
        apply loop_exit0
        · simp only [fillLoop1]
          iterate 21 kstep [hl2, hlen, sub_m1]
          exact Runs.br_if_not (s := []) rfl (Runs.nil _)
        exact Runs.nil _
      · simp only [afterBlock, List.drop_zero, List.append_nil]
        iterate 5 kstep [hl3, hlen]
        exact Runs.br_if_taken (s := []) rfl (by decide)
    · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
      exact Runs.nil _
  · simp [ByteArray.size_set!]
  · intro c hc
    interval_cases c <;>
      simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, ByteArray.get!_set!_same, sub_m1] <;> simp [orByte]
  · intro a ha
    simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, sub_m1]
  · simp [hlen]
  · intro k h1 h3 h5 h6 h7 h14
    simp [List.getElem?_set, h1, h3, h5, h6, h7, h14, Ne.symm h1, Ne.symm h3, Ne.symm h5, Ne.symm h6,
      Ne.symm h7, Ne.symm h14]

theorem fill_3 {σ} (env : Env σ) (st : Store σ) (F i : Nat) (ls : List Val) 
    (hi : i < 8) (hlen : ls.length = 35)
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 i)))
    (hF : F + 48 ≤ st.mem.size) (hF0 : 48 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hl3 : ls[3]? = some (.i32 (BitVec.ofInt 32 (3))))
    : FillR env st F i (3) ls := by
  have h3 : BitVec.ofInt 32 (3) = 3#32 := by decide
  rw [h3] at hl3
  refine ⟨?mem, ?locs, ?run, ?_, ?_, ?_, ?_, ?_⟩
  case run =>
    apply Runs.block_head (np := 0) (nr := 0) (by rfl)
    · simp only [ksFill]
      kstep [hl3, hlen]
      kstep [hlen]
      kstep [hlen]
      apply Runs.br_if_not (s := []) (by simp)
      iterate 4 kstep [hl8, hlen]
      iterate 9 kstep [hl3, hlen]
      apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 2#32) (by rfl) rfl (by decide)
      · apply loop_again0
        · simp only [fillLoop1]
          iterate 21 kstep [hl2, hlen, sub_m1]
          exact Runs.br_if_taken (s := []) rfl (by decide)
        apply loop_exit0
        · simp only [fillLoop1]
          iterate 21 kstep [hl2, hlen, sub_m1]
          exact Runs.br_if_not (s := []) rfl (Runs.nil _)
        exact Runs.nil _
      · simp only [afterBlock, List.drop_zero, List.append_nil]
        iterate 5 kstep [hl3, hlen]
        exact Runs.br_if_taken (s := []) rfl (by decide)
    · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
      exact Runs.nil _
  · simp [ByteArray.size_set!]
  · intro c hc
    interval_cases c <;>
      simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, ByteArray.get!_set!_same, sub_m1] <;> simp [orByte]
  · intro a ha
    simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, sub_m1]
  · simp [hlen]
  · intro k h1 h3 h5 h6 h7 h14
    simp [List.getElem?_set, h1, h3, h5, h6, h7, h14, Ne.symm h1, Ne.symm h3, Ne.symm h5, Ne.symm h6,
      Ne.symm h7, Ne.symm h14]

theorem fill_4 {σ} (env : Env σ) (st : Store σ) (F i : Nat) (ls : List Val) 
    (hi : i < 8) (hlen : ls.length = 35)
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 i)))
    (hF : F + 48 ≤ st.mem.size) (hF0 : 48 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hl3 : ls[3]? = some (.i32 (BitVec.ofInt 32 (4))))
    : FillR env st F i (4) ls := by
  have h3 : BitVec.ofInt 32 (4) = 4#32 := by decide
  rw [h3] at hl3
  refine ⟨?mem, ?locs, ?run, ?_, ?_, ?_, ?_, ?_⟩
  case run =>
    apply Runs.block_head (np := 0) (nr := 0) (by rfl)
    · simp only [ksFill]
      kstep [hl3, hlen]
      kstep [hlen]
      kstep [hlen]
      apply Runs.br_if_not (s := []) (by simp)
      iterate 4 kstep [hl8, hlen]
      iterate 9 kstep [hl3, hlen]
      apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl) rfl (by decide)
      · apply loop_exit0
        · simp only [fillLoop1]
          iterate 21 kstep [hl2, hlen, sub_m1]
          exact Runs.br_if_not (s := []) rfl (Runs.nil _)
        exact Runs.nil _
      · simp only [afterBlock, List.drop_zero, List.append_nil]
        iterate 5 kstep [hl3, hlen]
        exact Runs.br_if_taken (s := []) rfl (by decide)
    · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
      exact Runs.nil _
  · simp [ByteArray.size_set!]
  · intro c hc
    interval_cases c <;>
      simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, ByteArray.get!_set!_same, sub_m1] <;> simp [orByte]
  · intro a ha
    simp (disch := (try simp only [ByteArray.size_set!]); omega) only [sub_add_lit, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceSub, ByteArray.get!_set!_ne, sub_m1]
  · simp [hlen]
  · intro k h1 h3 h5 h6 h7 h14
    simp [List.getElem?_set, h1, h3, h5, h6, h7, h14, Ne.symm h1, Ne.symm h3, Ne.symm h5, Ne.symm h6,
      Ne.symm h7, Ne.symm h14]

theorem sle5 (x : Int) (h1 : 5 ≤ x) (h2 : x ≤ 255) : (5#32 : BitVec 32).sle (BitVec.ofInt 32 x) = true := by
  simp only [BitVec.sle, decide_eq_true_eq, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have : (5#32 : BitVec 32).toInt = 5 := by decide
  omega

theorem fill_ge5 {σ} (env : Env σ) (st : Store σ) (F i : Nat) (ls : List Val)
    (x : Int) (hx : 5 ≤ x) (hx2 : x ≤ 255) (hlen : ls.length = 35)
    (hl3 : ls[3]? = some (.i32 (BitVec.ofInt 32 x))) : FillR env st F i x ls := by
  refine ⟨st.mem, ls, ?_, rfl, ?_, fun a _ => rfl, hlen, fun _ _ _ _ _ _ _ => rfl⟩
  · apply Runs.block_head (np := 0) (nr := 0) (by rfl)
    · simp only [ksFill]
      kstep [hl3, hlen]
      kstep [hlen]
      kstep [hlen, sle5 x hx hx2]
      exact Runs.br_if_taken (s := []) rfl (by decide)
    · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
      exact Runs.nil _
  · intro c hc; rw [if_neg (by omega)]

theorem fill_sim {σ} (env : Env σ) (st : Store σ) (F i : Nat) (ls : List Val)
    (hi : i < 8) (hlen : ls.length = 35)
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 i)))
    (hF : F + 48 ≤ st.mem.size) (hF0 : 48 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (x : Int) (hx1 : -1 ≤ x) (hx2 : x ≤ 255)
    (hl3 : ls[3]? = some (.i32 (BitVec.ofInt 32 x))) : FillR env st F i x ls := by
  rcases (show x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ 5 ≤ x by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | h5
  · exact fill_m1 env st F i ls hi hlen hl2 hl8 hF hF0 hsz hl3
  · exact fill_0 env st F i ls hi hlen hl2 hl8 hF hF0 hsz hl3
  · exact fill_1 env st F i ls hi hlen hl2 hl8 hF hF0 hsz hl3
  · exact fill_2 env st F i ls hi hlen hl2 hl8 hF hF0 hsz hl3
  · exact fill_3 env st F i ls hi hlen hl2 hl8 hF hF0 hsz hl3
  · exact fill_4 env st F i ls hi hlen hl2 hl8 hF hF0 hsz hl3
  · exact fill_ge5 env st F i ls x h5 hx2 hlen hl3

/-! ## One iteration and the loop -/

/-- The refund of suit `s` (bit `2^s` of `kb`, king value `V`), as the code subtracts it. -/
def refundW (kb s V : Nat) : Int := if kb &&& 2 ^ s = 0 then 13 - (V : Int) else 0

theorem suit_sim' {σ} (env : Env σ) (st : Store σ) (s off P kb : Nat) (x : Int) (ls : List Val)
    (rest : List Instr) (r : Signal × Cfg σ) (hs : s < 8) (hkb : kb < 256)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl1 : ls[1]? = some (.i32 (BitVec.ofNat 32 kb))) (hl3 : ls[3]? = some (.i32 (BitVec.ofInt 32 x)))
    (hP : P + off + 1 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (h : Runs env rest ⟨st, ls.set 3 (.i32 (BitVec.ofInt 32
        (x - refundW kb s ((st.mem.get! (P + off)).toNat % 16)))), []⟩ r) :
    Runs env (ksSuit (2 ^ s) off ++ rest) ⟨st, ls, []⟩ r := by
  have h2s : 2 ^ s < 256 := by
    calc 2 ^ s < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) hs
      _ = 256 := rfl
  apply suit_sim env st (2 ^ s) off P kb x ls rest r h2s hkb hlen hl0 hl1 hl3 hP hsz
  by_cases hz : kb &&& 2 ^ s = 0
  · rw [if_pos hz]
    simp only [refundW, if_pos hz] at h
    rw [show x - (13 - (((st.mem.get! (P + off)).toNat % 16 : Nat) : Int)) =
      x + ((st.mem.get! (P + off)).toNat % 16 : Nat) - 13 by omega] at h
    exact h
  · rw [if_neg hz]
    simp only [refundW, if_neg hz, sub_zero] at h
    have : ls.set 3 (.i32 (BitVec.ofInt 32 x)) = ls := by
      apply List.ext_getElem?
      intro n
      simp only [List.getElem?_set]
      split_ifs with h1 h2 <;> simp_all
    rw [this] at h
    exact h

/-- The effective space the code computes: `usedSpace` minus the refunds. -/
def spaceW (us kb V0 V1 V2 V3 : Nat) : Int :=
  us - refundW kb 0 V0 - refundW kb 1 V1 - refundW kb 2 V2 - refundW kb 3 V3

theorem space_sim {σ} (env : Env σ) (st : Store σ) (P i sv us : Nat) (ls : List Val)
    (hus : us < 256) (hi : i < 16) (hsv : sv < 16)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 us)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 i)))
    (hl11 : ls[11]? = some (.i32 (BitVec.ofNat 32 (1344 + sv))))
    (hl13 : ls[13]? = some (.i32 (BitVec.ofNat 32 us - 13#32)))
    (hl19 : ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))))
    (hP : P + 36 ≤ st.mem.size) (hbig : 2098812 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) :
    Runs env (ksHead ++ ksSuit0 ++ ksSuit 2 29 ++ ksSuit 4 30 ++ ksSuit 8 31) ⟨st, ls, []⟩
      (.normal, ⟨st, ((ls.set 3 (.i32 (BitVec.ofNat 32 us))).set 1
        (.i32 (BitVec.ofNat 32 (st.mem.get! (i + (1344 + sv))).toNat))).set 3
        (.i32 (BitVec.ofInt 32 (spaceW us (st.mem.get! (i + (1344 + sv))).toNat
          ((st.mem.get! (P + 28)).toNat % 16) ((st.mem.get! (P + 29)).toNat % 16)
          ((st.mem.get! (P + 30)).toNat % 16) ((st.mem.get! (P + 31)).toNat % 16)))), []⟩) := by
  generalize hkb : (st.mem.get! (i + (1344 + sv))).toNat = kb
  have hkb' : kb < 256 := by rw [← hkb]; exact UInt8.toNat_lt _
  rw [show ksHead ++ ksSuit0 ++ ksSuit 2 29 ++ ksSuit 4 30 ++ ksSuit 8 31 =
    ksHead ++ ksSuit0 ++ (ksSuit (2 ^ 1) 29 ++ (ksSuit (2 ^ 2) 30 ++ (ksSuit (2 ^ 3) 31 ++ []))) by
      simp only [List.append_assoc, List.append_nil]; rfl]
  apply head_sim env st P i sv us kb ls _ _ hus hi hsv hlen hl4 hl8 hl11 hl13 hl19 hkb hP hbig hsz
  apply suit_sim' env st 1 29 P kb _ _ _ _ (by decide) hkb' (by simp [hlen])
    (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self, hl0])
    (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self])
    (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self]; rfl) (by omega) hsz
  apply suit_sim' env st 2 30 P kb _ _ _ _ (by decide) hkb' (by simp [hlen])
    (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self, hl0])
    (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self])
    (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self]; rfl) (by omega) hsz
  apply suit_sim' env st 3 31 P kb _ _ _ _ (by decide) hkb' (by simp [hlen])
    (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self, hl0])
    (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self])
    (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self]; rfl) (by omega) hsz
  simp only [List.set_set]
  have : (↑us - if kb &&& 1 = 0 then 13 - (((st.mem.get! (P + 28)).toNat % 16 : Nat) : Int) else 0) =
      (us : Int) - refundW kb 0 ((st.mem.get! (P + 28)).toNat % 16) := by simp [refundW]
  rw [this]
  exact Runs.nil _

theorem ks_iter {σ} (env : Env σ) (st : Store σ) (P F i sv us nb : Nat) (ls : List Val)
    (hus : us < 256) (hi : i < 8) (hsv : sv < 16) (hnb : nb < 256)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 us)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 i)))
    (hl10 : ls[10]? = some (.i32 (BitVec.ofNat 32 nb)))
    (hl11 : ls[11]? = some (.i32 (BitVec.ofNat 32 (1344 + sv))))
    (hl13 : ls[13]? = some (.i32 (BitVec.ofNat 32 us - 13#32)))
    (hl19 : ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))))
    (hP : P + 36 ≤ st.mem.size) (hbig : 2098812 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hF : F + 48 ≤ st.mem.size) (hF0 : 48 ≤ F)
    (hV : ∀ s, s < 4 → (st.mem.get! (P + 28 + s)).toNat % 16 ≤ 13)
    (hx : -1 ≤ spaceW us (st.mem.get! (i + (1344 + sv))).toNat
          ((st.mem.get! (P + 28)).toNat % 16) ((st.mem.get! (P + 29)).toNat % 16)
          ((st.mem.get! (P + 30)).toNat % 16) ((st.mem.get! (P + 31)).toNat % 16)) :
    ∃ (M' : ByteArray) (ls' : List Val),
      Runs env f6ksBody ⟨st, ls, []⟩
        (if i + 1 = nb then .normal else .br 0, ⟨{ st with mem := M' }, ls', []⟩) ∧
      M'.size = st.mem.size ∧
      (∀ c, c < 6 → M'.get! (F + 40 + c) =
        if (c : Int) ≤ 4 - spaceW us (st.mem.get! (i + (1344 + sv))).toNat
          ((st.mem.get! (P + 28)).toNat % 16) ((st.mem.get! (P + 29)).toNat % 16)
          ((st.mem.get! (P + 30)).toNat % 16) ((st.mem.get! (P + 31)).toNat % 16)
        then orByte (st.mem.get! (F + 40 + c)) i else st.mem.get! (F + 40 + c)) ∧
      (∀ a, a < F + 40 ∨ F + 46 ≤ a → M'.get! a = st.mem.get! a) ∧
      ls'.length = 35 ∧
      (∀ k, k ≠ 1 → k ≠ 3 → k ≠ 5 → k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 14 → ls'[k]? = ls[k]?) ∧
      ls'[8]? = some (.i32 (BitVec.ofNat 32 (i + 1))) := by
  have R1 := space_sim env st P i sv us ls hus (by omega) hsv hlen hl0 hl4 hl8 hl11 hl13 hl19 hP hbig hsz
  generalize hX : spaceW us (st.mem.get! (i + (1344 + sv))).toNat
          ((st.mem.get! (P + 28)).toNat % 16) ((st.mem.get! (P + 29)).toNat % 16)
          ((st.mem.get! (P + 30)).toNat % 16) ((st.mem.get! (P + 31)).toNat % 16) = x at R1 hx ⊢
  have hx2 : x ≤ 255 := by
    have h0 : (st.mem.get! (P + 28)).toNat % 16 ≤ 13 := hV 0 (by omega)
    have h1 : (st.mem.get! (P + 29)).toNat % 16 ≤ 13 := hV 1 (by omega)
    have h2 : (st.mem.get! (P + 30)).toNat % 16 ≤ 13 := hV 2 (by omega)
    have h3 : (st.mem.get! (P + 31)).toNat % 16 ≤ 13 := hV 3 (by omega)
    rw [← hX]; simp only [spaceW, refundW]; split_ifs <;> omega
  generalize hL1 : ((ls.set 3 (.i32 (BitVec.ofNat 32 us))).set 1
        (.i32 (BitVec.ofNat 32 (st.mem.get! (i + (1344 + sv))).toNat))).set 3
        (.i32 (BitVec.ofInt 32 x)) = L1 at R1
  have hL1k : ∀ k, k ≠ 1 → k ≠ 3 → L1[k]? = ls[k]? := fun k h1 h3 => by
    rw [← hL1]; simp [Ne.symm h1, Ne.symm h3]
  have hL1len : L1.length = 35 := by rw [← hL1]; simp [hlen]
  have hL13 : L1[3]? = some (.i32 (BitVec.ofInt 32 x)) := by rw [← hL1]; simp [hlen]
  obtain ⟨M', ls1, R2, hMs, hMc, hMf, hl1len, hl1k⟩ := fill_sim env st F i L1 hi hL1len
    (by rw [hL1k 2 (by decide) (by decide), hl2]) (by rw [hL1k 8 (by decide) (by decide), hl8])
    hF hF0 hsz x hx hx2 hL13
  have h8 : ls1[8]? = some (.i32 (BitVec.ofNat 32 i)) := by
    rw [hl1k 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hL1k 8 (by decide) (by decide), hl8]
  have h10 : ls1[10]? = some (.i32 (BitVec.ofNat 32 nb)) := by
    rw [hl1k 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hL1k 10 (by decide) (by decide), hl10]
  refine ⟨M', ls1.set 8 (.i32 (BitVec.ofNat 32 (i + 1))), ?_, hMs, hMc, hMf, by simp [hl1len], ?_, by simp [hl1len]⟩
  · rw [f6ksBody_eq, List.append_assoc]
    refine Runs.append R1 (Runs.append R2 ?_)
    simp only [ksTail]
    wstep [h8, hl1len]
    wstep
    wstep
    wstep [hl1len]
    wstep [h10, hl1len, List.getElem?_set, List.length_set]
    wstep
    by_cases he : i + 1 = nb
    · rw [if_pos he]
      apply Runs.br_if_not (s := []) (by simp [he])
      exact Runs.nil _
    · rw [if_neg he]
      exact Runs.br_if_taken (s := []) (v := 1#32) (by simp [he]) (by decide)
  · intro k h1 h3 h5 h6 h7 h8' h14
    rw [List.getElem?_set_ne (Ne.symm h8'), hl1k k h1 h3 h5 h6 h7 h14, hL1k k h1 h3]

theorem orByte_testBit (v : UInt8) (i b : Nat) (hi : i < 8) :
    (orByte v i).toNat.testBit b = (v.toNat.testBit b || decide (b = i)) := by
  have hv := v.toNat_lt
  have h2 : 2 ^ i < 256 := by
    calc 2 ^ i < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) hi
      _ = 256 := rfl
  have hor : v.toNat ||| 2 ^ i < 256 := Nat.or_lt_two_pow (n := 8) hv h2
  have : (orByte v i).toNat = v.toNat ||| 2 ^ i := by
    simp only [orByte, BitVec.toNat_or, toNat_ofNat32, UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 2 ^ i < 2 ^ 32)]
    exact Nat.mod_eq_of_lt (by simpa using hor)
  rw [this, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : b = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The six `possibleKings` bytes after configurations `0 … i-1`, bit by bit. -/
def KSBytes (M : ByteArray) (F : Nat) (xs : Nat → Int) (i : Nat) : Prop :=
  ∀ c, c < 6 → ∀ b, b < 8 → ((M.get! (F + 40 + c)).toNat.testBit b = true ↔ (b < i ∧ (c : Int) ≤ 4 - xs b))

theorem ks_step {σ} (env : Env σ) (M0 : ByteArray) (P F sv us nb : Nat) (xs : Nat → Int)
    (hxs : ∀ b, b < nb → xs b = spaceW us (M0.get! (b + (1344 + sv))).toNat
          ((M0.get! (P + 28)).toNat % 16) ((M0.get! (P + 29)).toNat % 16)
          ((M0.get! (P + 30)).toNat % 16) ((M0.get! (P + 31)).toNat % 16))
    (hxb : ∀ b, b < nb → -1 ≤ xs b)
    (hV : ∀ s, s < 4 → (M0.get! (P + 28 + s)).toNat % 16 ≤ 13)
    (hus : us < 256) (hsv : sv < 16) (hnb : nb ≤ 8)
    (hP : P + 36 ≤ M0.size) (hbig : 2098812 ≤ M0.size) (hsz : M0.size < 2 ^ 32)
    (hF : F + 48 ≤ M0.size) (hF0 : 2000 ≤ F) (hFP : F + 46 ≤ P)
    (i : Nat) (st : Store σ) (ls : List Val) (hi : i < nb)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 us)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 i)))
    (hl10 : ls[10]? = some (.i32 (BitVec.ofNat 32 nb)))
    (hl11 : ls[11]? = some (.i32 (BitVec.ofNat 32 (1344 + sv))))
    (hl13 : ls[13]? = some (.i32 (BitVec.ofNat 32 us - 13#32)))
    (hl19 : ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))))
    (hms : st.mem.size = M0.size) (hmf : ∀ a, a < F + 40 ∨ F + 46 ≤ a → st.mem.get! a = M0.get! a)
    (hks : KSBytes st.mem F xs i) :
    ∃ (M1 : ByteArray) (ls1 : List Val),
      Runs env f6ksBody ⟨st, ls, []⟩ (if i + 1 = nb then .normal else .br 0, ⟨{ st with mem := M1 }, ls1, []⟩) ∧
      M1.size = M0.size ∧ (∀ a, a < F + 40 ∨ F + 46 ≤ a → M1.get! a = M0.get! a) ∧
      KSBytes M1 F xs (i + 1) ∧ ls1.length = 35 ∧
      (∀ k, k ≠ 1 → k ≠ 3 → k ≠ 5 → k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 14 → ls1[k]? = ls[k]?) ∧
      ls1[8]? = some (.i32 (BitVec.ofNat 32 (i + 1))) := by
  have hm : ∀ a, a < F + 40 ∨ F + 46 ≤ a → st.mem.get! a = M0.get! a := hmf
  have hkb : (st.mem.get! (i + (1344 + sv))) = M0.get! (i + (1344 + sv)) := hm _ (Or.inl (by omega))
  have k0 : st.mem.get! (P + 28) = M0.get! (P + 28) := hm _ (Or.inr (by omega))
  have k1 : st.mem.get! (P + 29) = M0.get! (P + 29) := hm _ (Or.inr (by omega))
  have k2 : st.mem.get! (P + 30) = M0.get! (P + 30) := hm _ (Or.inr (by omega))
  have k3 : st.mem.get! (P + 31) = M0.get! (P + 31) := hm _ (Or.inr (by omega))
  have hV' : ∀ s, s < 4 → (st.mem.get! (P + 28 + s)).toNat % 16 ≤ 13 := fun s hs => by
    rw [hm _ (Or.inr (by omega))]; exact hV s hs
  obtain ⟨M1, ls1, R, hM1s, hM1c, hM1f, hl1len, hl1k, hl18⟩ :=
    ks_iter env st P F i sv us nb ls hus (by omega) hsv (by omega) hlen hl0 hl2 hl4 hl8 hl10 hl11 hl13
      hl19 (by omega) (by omega) (by omega) (by omega) (by omega) hV'
      (by rw [hkb, k0, k1, k2, k3, ← hxs i hi]; exact hxb i hi)
  rw [hkb, k0, k1, k2, k3, ← hxs i hi] at hM1c
  refine ⟨M1, ls1, R, by omega, fun a ha => by rw [hM1f a ha, hm a ha], ?_, hl1len, hl1k, hl18⟩
  intro c hc b hb
  rw [hM1c c hc]
  split_ifs with hcx
  · rw [orByte_testBit _ _ _ (by omega), Bool.or_eq_true, hks c hc b hb]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨by omega, h2⟩
      · have := of_decide_eq_true h; subst this; exact ⟨by omega, hcx⟩
    · rintro ⟨h1, h2⟩
      by_cases hbi : b = i
      · exact Or.inr (decide_eq_true hbi)
      · exact Or.inl ⟨by omega, h2⟩
  · rw [hks c hc b hb]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hbi : b = i
      · subst hbi; exact absurd h2 hcx
      · exact ⟨by omega, h2⟩

theorem ks_loop {σ} (env : Env σ) (M0 : ByteArray) (P F sv us nb : Nat) (xs : Nat → Int)
    (hxs : ∀ b, b < nb → xs b = spaceW us (M0.get! (b + (1344 + sv))).toNat
          ((M0.get! (P + 28)).toNat % 16) ((M0.get! (P + 29)).toNat % 16)
          ((M0.get! (P + 30)).toNat % 16) ((M0.get! (P + 31)).toNat % 16))
    (hxb : ∀ b, b < nb → -1 ≤ xs b)
    (hV : ∀ s, s < 4 → (M0.get! (P + 28 + s)).toNat % 16 ≤ 13)
    (hus : us < 256) (hsv : sv < 16) (hnb : nb ≤ 8)
    (hP : P + 36 ≤ M0.size) (hbig : 2098812 ≤ M0.size) (hsz : M0.size < 2 ^ 32)
    (hF : F + 48 ≤ M0.size) (hF0 : 2000 ≤ F) (hFP : F + 46 ≤ P) :
    ∀ n i (st : Store σ) (ls : List Val), i + 1 + n = nb →
      ls.length = 35 → ls[0]? = some (.i32 (BitVec.ofNat 32 P)) →
      ls[2]? = some (.i32 (BitVec.ofNat 32 F)) →
      ls[4]? = some (.i32 (BitVec.ofNat 32 us)) →
      ls[8]? = some (.i32 (BitVec.ofNat 32 i)) →
      ls[10]? = some (.i32 (BitVec.ofNat 32 nb)) →
      ls[11]? = some (.i32 (BitVec.ofNat 32 (1344 + sv))) →
      ls[13]? = some (.i32 (BitVec.ofNat 32 us - 13#32)) →
      ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))) →
      st.mem.size = M0.size → (∀ a, a < F + 40 ∨ F + 46 ≤ a → st.mem.get! a = M0.get! a) →
      KSBytes st.mem F xs i →
      ∃ (M' : ByteArray) (ls' : List Val),
        Runs env [.loop .empty f6ksBody] ⟨st, ls, []⟩ (.normal, ⟨{ st with mem := M' }, ls', []⟩) ∧
        M'.size = M0.size ∧ (∀ a, a < F + 40 ∨ F + 46 ≤ a → M'.get! a = M0.get! a) ∧
        KSBytes M' F xs nb ∧ ls'.length = 35 ∧
        (∀ k, k ≠ 1 → k ≠ 3 → k ≠ 5 → k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 14 → ls'[k]? = ls[k]?) := by
  intro n
  induction n with
  | zero =>
    intro i st ls hn hlen hl0 hl2 hl4 hl8 hl10 hl11 hl13 hl19 hms hmf hks
    obtain ⟨M1, ls1, R, hM1s, hM1f, hks1, hl1len, hl1k, -⟩ := ks_step env M0 P F sv us nb xs hxs hxb hV
      hus hsv hnb hP hbig hsz hF hF0 hFP i st ls (by omega) hlen hl0 hl2 hl4 hl8 hl10 hl11 hl13 hl19
      hms hmf hks
    rw [if_pos (by omega)] at R
    refine ⟨M1, ls1, ?_, hM1s, hM1f, by rw [← hn]; exact hks1, hl1len, hl1k⟩
    exact loop_exit0 R (Runs.nil _)
  | succ n ih =>
    intro i st ls hn hlen hl0 hl2 hl4 hl8 hl10 hl11 hl13 hl19 hms hmf hks
    obtain ⟨M1, ls1, R, hM1s, hM1f, hks1, hl1len, hl1k, hl18⟩ := ks_step env M0 P F sv us nb xs hxs hxb hV
      hus hsv hnb hP hbig hsz hF hF0 hFP i st ls (by omega) hlen hl0 hl2 hl4 hl8 hl10 hl11 hl13 hl19
      hms hmf hks
    rw [if_neg (by omega)] at R
    have g : ∀ k, k ≠ 1 → k ≠ 3 → k ≠ 5 → k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 14 → ls1[k]? = ls[k]? := hl1k
    obtain ⟨M2, ls2, R2, hM2s, hM2f, hks2, hl2len, hl2k⟩ := ih (i + 1) { st with mem := M1 } ls1 (by omega)
      hl1len (by rw [g 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl0])
      (by rw [g 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl2])
      (by rw [g 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl4])
      hl18
      (by rw [g 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl10])
      (by rw [g 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl11])
      (by rw [g 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl13])
      (by rw [g 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl19])
      hM1s hM1f hks1
    refine ⟨M2, ls2, loop_again0 R R2, hM2s, hM2f, hks2, hl2len, fun k h1 h3 h5 h6 h7 h8 h14 => ?_⟩
    rw [hl2k k h1 h3 h5 h6 h7 h8 h14, g k h1 h3 h5 h6 h7 h8 h14]

end Wasm.Func6KS
