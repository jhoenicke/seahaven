import Wasm.Step
import Seahaven.Wasm.SolverCode
import Seahaven.Wasm.SolverLayout
import Seahaven.SolverRealSpec

/-!
# The wasm `SolverCleanupPile` refines `Solver.cleanupPile`

Function 2 of `static/solver.wasm` is the compiled `SolverCleanupPile`
(`solver.c`), the only solver helper the compiler did not inline.  It takes the
pile index and a pointer to a 36-byte `SolverPosType`, and returns the forced
king configurations.

The Lean side is already characterised by `cleanupPile_nonempty_eq`
(`SolverRealSpec.lean`): the merge loop runs `m` times and the freed loop `f`
times, with the guards as stated there.  The wasm side shows that the compiled
loops (rotated by the compiler) run exactly as often (`merge_loop`,
`freed_loop`), and that the tail computes the same position.
-/

namespace Wasm.CleanupSim

open Wasm SolverLayout

def mergeLoopBody : List Instr := [ .local_get 2, .local_get 13, .binop .i32 .add, .i32_const 2, .binop .i32 .sub, .load .i32 .w8 false ⟨0, 0⟩, .local_tee 7, .local_get 4, .i32_const 1, .binop .i32 .add, .rel .i32 .ne, .if_ .empty [ .local_get 2, .local_set 5, .br 2] [], .local_get 1, .local_get 1, .load .i32 .w32 false ⟨2, 0⟩, .local_get 10, .binop .i32 .sub, .store .i32 .w32 ⟨2, 0⟩, .local_get 2, .i32_const 1, .binop .i32 .sub, .local_set 2, .local_get 7, .local_set 4, .local_get 3, .i32_const 1, .binop .i32 .add, .local_tee 3, .local_get 6, .rel .i32 .ne, .br_if 0]

def freedLoopBody : List Instr := [ .local_get 1, .local_get 1, .load .i32 .w8 false ⟨0, 32⟩, .i32_const 1, .binop .i32 .sub, .store .i32 .w8 ⟨0, 32⟩, .local_get 3, .i32_const 1, .binop .i32 .add, .local_set 3, .local_get 2, .i32_const 1, .binop .i32 .sub, .local_tee 2, .local_get 6, .load .i32 .w8 false ⟨0, 24⟩, .local_tee 7, .rel .i32 .le_u, .br_if 1, .local_get 2, .load .i32 .w8 false ⟨0, 2098688⟩, .local_get 9, .local_get 2, .load .i32 .w8 false ⟨0, 2098624⟩, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .rel .i32 .ge_u, .br_if 0]

/-! ## The merge loop -/

/-- Repeated `hash -= ph` of the merge loop. -/
def iterSub (h ph : BitVec 32) : Nat → BitVec 32
  | 0 => h
  | i + 1 => iterSub h ph i - ph

theorem readLE_writeLE_four {m : ByteArray} {a v : Nat} (h : a + 4 ≤ m.size) :
    readLE (writeLE m a 4 v) a 4 = v % 2 ^ 32 := by
  simp only [readLE, readLE.go, writeLE, writeLE.go, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
  simp (disch := ((try simp only [ByteArray.size_set!]); omega)) only [ByteArray.get!_set!_same,
    ByteArray.get!_set!_ne]
  simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMul]
  omega

theorem merge_loop {σ} (env : Env σ) (st : Store σ) (P B13 d0 b0 m : Nat) (h0 ph : BitVec 32)
    (M0 : ByteArray) (x0 x8 x9 x11 x12 : Val)
    (hP : B13 + 5 ≤ P) (hsz : P + 36 ≤ M0.size) (hsz2 : M0.size < 2 ^ 32) (hd0 : d0 ≤ 5)
    (hb0 : b0 < 64) (hm : m < d0)
    (hg : ∀ i, i < m → (M0.get! (d0 - i + B13 - 2)).toNat = b0 + i + 1)
    (hx : 1 < d0 - m → (M0.get! (d0 - m + B13 - 2)).toNat ≠ b0 + m + 1) :
    ∀ n i, m - i = n → i ≤ m → 1 < d0 - i → ∀ (Mi : ByteArray) (y7 : Val),
      Mi.size = M0.size → (∀ a, P + 4 ≤ a ∨ a < P → Mi.get! a = M0.get! a) →
      readLE Mi P 4 = (iterSub h0 ph i).toNat →
      ∃ Mf y7', Mf.size = M0.size ∧ (∀ a, P + 4 ≤ a ∨ a < P → Mf.get! a = M0.get! a) ∧
        readLE Mf P 4 = (iterSub h0 ph m).toNat ∧
        RunsI env (.loop .empty mergeLoopBody)
          ⟨{ st with mem := Mi }, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (d0 - i)),
            .i32 (BitVec.ofNat 32 (1 + i)), .i32 (BitVec.ofNat 32 (b0 + i)), .i32 (BitVec.ofNat 32 1),
            .i32 (BitVec.ofNat 32 d0), y7, x8, x9, .i32 ph, x11, x12, .i32 (BitVec.ofNat 32 B13)], []⟩
          (if 1 < d0 - m then .br 0 else .normal,
           ⟨{ st with mem := Mf }, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (d0 - m)),
            .i32 (BitVec.ofNat 32 (1 + m)), .i32 (BitVec.ofNat 32 (b0 + m)),
            .i32 (BitVec.ofNat 32 (if 1 < d0 - m then d0 - m else 1)),
            .i32 (BitVec.ofNat 32 d0), y7', x8, x9, .i32 ph, x11, x12, .i32 (BitVec.ofNat 32 B13)], []⟩) := by
  intro n
  induction n with
  | zero =>
    intro i hn him hdi Mi y7 hMs hMf hMh
    have hi : i = m := by omega
    subst hi
    have hne := hx hdi
    refine ⟨Mi, ?y7, hMs, hMf, hMh, ?run⟩
    case run =>
      simp only [hdi, if_true]
      refine RunsI.of_eq (RunsI.loop_out (c1 := ?c1) (k := 0) (np := 0) (nr := 0) (by rfl) ?body) ?eq
      case body =>
        simp only [mergeLoopBody]
        iterate 11 wstep
        have hne' : (Mi.get! (d0 - i + B13 - 2)).toNat ≠ b0 + i + 1 := by
          rw [hMf _ (by omega)]; exact hne
        simp only [hne', ne_eq, not_false_eq_true, decide_true, if_true]
        refine Runs.if_head_then (sig := ?sg) (c1 := ?cc) (np := 0) (nr := 0) (by rfl) rfl
          (by decide) ?thn ?aft
        case thn =>
          wstep; wstep
          exact Runs.br_head _
        case aft => rfl
      case eq =>
        rfl
  | succ n ih =>
    intro i hn him hdi Mi y7 hMs hMf hMh
    have him' : i < m := by omega
    have hrd : (Mi.get! (d0 - i + B13 - 2)).toNat = b0 + i + 1 := by
      rw [hMf _ (by omega)]; exact hg i him'
    -- one matching iteration, up to the final 
    have hbody : ∀ (r : Signal × Cfg σ), Runs env [.br_if 0]
        ⟨{ st with mem := writeLE Mi P 4 (iterSub h0 ph (i + 1)).toNat },
         [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (d0 - i - 1)),
          .i32 (BitVec.ofNat 32 (1 + i + 1)), .i32 (BitVec.ofNat 32 (b0 + i + 1)), .i32 (BitVec.ofNat 32 1),
          .i32 (BitVec.ofNat 32 d0), .i32 (BitVec.ofNat 32 (b0 + i + 1)), x8, x9, .i32 ph, x11, x12,
          .i32 (BitVec.ofNat 32 B13)],
         [.i32 (if decide (1 + i + 1 ≠ d0) = true then 1 else 0)]⟩ r →
        Runs env mergeLoopBody
          ⟨{ st with mem := Mi }, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (d0 - i)),
            .i32 (BitVec.ofNat 32 (1 + i)), .i32 (BitVec.ofNat 32 (b0 + i)), .i32 (BitVec.ofNat 32 1),
            .i32 (BitVec.ofNat 32 d0), y7, x8, x9, .i32 ph, x11, x12, .i32 (BitVec.ofNat 32 B13)], []⟩ r := by
      intro r hr
      simp only [mergeLoopBody]
      iterate 11 wstep
      simp only [hrd, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      refine Runs.if_head_else (sig := .normal) (c1 := ?cc2) (np := 0) (nr := 0) (by rfl) rfl
        ?nb ?aft
      case nb => exact Runs.nil _
      simp only [afterBlock]
      iterate 18 wstep
      simp only [hMh, ofNat32_toNat] at *
      exact hr
    have hMs' : (writeLE Mi P 4 (iterSub h0 ph (i + 1)).toNat).size = M0.size := by simp [hMs]
    have hMf' : ∀ a, P + 4 ≤ a ∨ a < P →
        (writeLE Mi P 4 (iterSub h0 ph (i + 1)).toNat).get! a = M0.get! a := fun a ha => by
      rw [writeLE_get!_outside (by omega)]; exact hMf a ha
    have hMh' : readLE (writeLE Mi P 4 (iterSub h0 ph (i + 1)).toNat) P 4 =
        (iterSub h0 ph (i + 1)).toNat := by
      rw [readLE_writeLE_four (by omega)]
      exact Nat.mod_eq_of_lt (iterSub h0 ph (i + 1)).isLt
    by_cases hlast : 1 + i + 1 = d0
    · obtain rfl : m = i + 1 := by omega
      refine ⟨_, .i32 (BitVec.ofNat 32 (b0 + i + 1)), hMs', hMf', hMh', ?_⟩
      refine RunsI.of_eq (RunsI.loop_exit (np := 0) (nr := 0) (by rfl)
        (hbody _ (Runs.br_if_not (s := []) (by simp [hlast]) (Runs.nil _)))) ?_
      simp only [show ¬ 1 < d0 - (i + 1) by omega, if_false,
        show d0 - i - 1 = d0 - (i + 1) by omega, show 1 + i + 1 = 1 + (i + 1) by omega,
        show b0 + i + 1 = b0 + (i + 1) by omega]
      rfl
    · obtain ⟨Mf, y7', hfs, hff, hfh, hr⟩ := ih (i + 1) (by omega) (by omega) (by omega) _
        (.i32 (BitVec.ofNat 32 (b0 + i + 1))) hMs' hMf' hMh'
      refine ⟨Mf, y7', hfs, hff, hfh, ?_⟩
      rw [show d0 - (i + 1) = d0 - i - 1 by omega, show 1 + (i + 1) = 1 + i + 1 by omega,
        show b0 + (i + 1) = b0 + i + 1 by omega] at hr
      exact RunsI.loop_again (np := 0) (nr := 0) (by rfl)
        (hbody _ (Runs.br_if_taken (v := 1) (s := []) (by simp [hlast]) (by decide))) hr

/-! ## The freed loop -/

theorem freed_loop {σ} (env : Env σ) (st : Store σ) (P s pc0 a0 fl0 f : Nat) (u0 : UInt8)
    (M0 : ByteArray) (x0 x4 x5 x8 x10 x11 x12 x13 : Val)
    (hP : 2098752 ≤ P) (hsz : P + 36 ≤ M0.size) (hsz2 : M0.size < 2 ^ 32) (hs : s < 4)
    (hpc : pc0 < 64) (hfl : fl0 + f < 256) (hf : f ≤ pc0)
    (hcp : ∀ x, x < 64 → (M0.get! (x + 2098624)).toNat < 10)
    (haces : (M0.get! (P + s + 24)).toNat = a0)
    (hG : ∀ j, j < f → a0 < pc0 - j ∧
      (M0.get! (P + 4 + (M0.get! (pc0 - j + 2098624)).toNat)).toNat ≤
        (M0.get! (pc0 - j + 2098688)).toNat)
    (hx : ¬ (a0 < pc0 - f ∧
      (M0.get! (P + 4 + (M0.get! (pc0 - f + 2098624)).toNat)).toNat ≤
        (M0.get! (pc0 - f + 2098688)).toNat)) :
    ∀ n j, f - j = n + 1 → ∀ (Mj : ByteArray),
      Mj.size = M0.size → (∀ a, a ≠ P + 32 → Mj.get! a = M0.get! a) →
      Mj.get! (P + 32) = u0 - UInt8.ofNat j →
      ∃ sig Mf, Mf.size = M0.size ∧ (∀ a, a ≠ P + 32 → Mf.get! a = M0.get! a) ∧
        Mf.get! (P + 32) = u0 - UInt8.ofNat f ∧ (sig = .normal ∨ sig = .br 0) ∧
        RunsI env (.loop .empty freedLoopBody)
          ⟨{ st with mem := Mj }, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (pc0 - j)),
            .i32 (BitVec.ofNat 32 (fl0 + j)), x4, x5, .i32 (BitVec.ofNat 32 (P + s)),
            .i32 (BitVec.ofNat 32 a0), x8, .i32 (BitVec.ofNat 32 (P + 4)), x10, x11, x12, x13], []⟩
          (sig, ⟨{ st with mem := Mf }, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (pc0 - f)),
            .i32 (BitVec.ofNat 32 (fl0 + f)), x4, x5, .i32 (BitVec.ofNat 32 (P + s)),
            .i32 (BitVec.ofNat 32 a0), x8, .i32 (BitVec.ofNat 32 (P + 4)), x10, x11, x12, x13], []⟩) := by
  intro n
  induction n with
  | zero =>
    intro j hn Mj hMs hMf hMu
    have hj : j + 1 = f := by omega
    subst hj
    have hgj := hG j (by omega)
    have hun : u0 - UInt8.ofNat j - UInt8.ofNat 1 = u0 - UInt8.ofNat (j + 1) := by
      rw [UInt8.sub_sub, ← UInt8.ofNat_add]
    simp only [freedLoopBody]
    by_cases hA : pc0 - j - 1 ≤ a0
    · refine ⟨.br 0, Mj.set! (P + 32) (u0 - UInt8.ofNat (j + 1)), by simp [hMs],
        fun a ha => by rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha), hMf a ha],
        by rw [ByteArray.get!_set!_same _ _ _ (by omega)], Or.inr rfl, ?_⟩
      refine RunsI.of_eq (RunsI.loop_out (c1 := ?c1) (k := 0) (np := 0) (nr := 0) (by rfl) ?body) ?eq
      case body =>
        iterate 3 wstep
        simp only [hMu]
        iterate 15 wstep
        rw [hMf (P + s + 24) (by omega), haces]
        simp only [hA, decide_true, if_true]
        refine Runs.br_if_taken (v := 1) (s := []) ?_ (by decide)
        rfl
      case eq =>
        simp only [hun, show pc0 - j - 1 = pc0 - (j + 1) by omega,
          show fl0 + j + 1 = fl0 + (j + 1) by omega]
        rfl
    · have hB := hx
      simp only [show a0 < pc0 - (j + 1) by omega, true_and, Nat.not_le] at hB
      refine ⟨.normal, Mj.set! (P + 32) (u0 - UInt8.ofNat (j + 1)), by simp [hMs],
        fun a ha => by rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha), hMf a ha],
        by rw [ByteArray.get!_set!_same _ _ _ (by omega)], Or.inl rfl, ?_⟩
      refine RunsI.of_eq (RunsI.loop_exit (c1 := ?c1) (np := 0) (nr := 0) (by rfl) ?body) ?eq
      case body =>
        iterate 3 wstep
        simp only [hMu]
        iterate 15 wstep
        rw [hMf (P + s + 24) (by omega), haces]
        simp only [show ¬ pc0 - j - 1 ≤ a0 by omega, decide_false, Bool.false_eq_true, if_false]
        refine Runs.br_if_not (s := []) ?hs0 ?_
        case hs0 => rfl
        iterate 5 wstep
        rw [hMf (pc0 - j - 1 + 2098624) (by omega), hMf (pc0 - j - 1 + 2098688) (by omega)]
        have hcpb := hcp (pc0 - j - 1) (by omega)
        have hB' := hB
        rw [show pc0 - (j + 1) = pc0 - j - 1 by omega] at hB'
        generalize (M0.get! (pc0 - j - 1 + 2098624)).toNat = xv at hcpb hB' ⊢
        have hyv := (M0.get! (pc0 - j - 1 + 2098688)).toNat_lt
        generalize (M0.get! (pc0 - j - 1 + 2098688)).toNat = yv at hB' hyv ⊢
        iterate 2 wstep
        rw [hMf (P + 4 + xv) (by omega)]
        have hzv := (M0.get! (P + 4 + xv)).toNat_lt
        generalize (M0.get! (P + 4 + xv)).toNat = zv at hB' hzv ⊢
        wstep
        simp only [show ¬ zv ≤ yv by omega, decide_false, Bool.false_eq_true, if_false]
        refine Runs.br_if_not (s := []) ?hs1 ?nil
        case hs1 => rfl
        case nil => exact Runs.nil _
      case eq =>
        simp only [hun, show pc0 - j - 1 = pc0 - (j + 1) by omega,
          show fl0 + j + 1 = fl0 + (j + 1) by omega]
        rfl
  | succ n ih =>
    intro j hn Mj hMs hMf hMu
    have hgj1 := hG (j + 1) (by omega)
    have hgj := hG j (by omega)
    have hun : u0 - UInt8.ofNat j - UInt8.ofNat 1 = u0 - UInt8.ofNat (j + 1) := by
      rw [UInt8.sub_sub, ← UInt8.ofNat_add]
    have hbody : Runs env freedLoopBody
        ⟨{ st with mem := Mj }, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (pc0 - j)),
          .i32 (BitVec.ofNat 32 (fl0 + j)), x4, x5, .i32 (BitVec.ofNat 32 (P + s)),
          .i32 (BitVec.ofNat 32 a0), x8, .i32 (BitVec.ofNat 32 (P + 4)), x10, x11, x12, x13], []⟩
        (.br 0, ⟨{ st with mem := Mj.set! (P + 32) (u0 - UInt8.ofNat j - UInt8.ofNat 1) },
          [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (pc0 - j - 1)),
          .i32 (BitVec.ofNat 32 (fl0 + j + 1)), x4, x5, .i32 (BitVec.ofNat 32 (P + s)),
          .i32 (BitVec.ofNat 32 a0), x8, .i32 (BitVec.ofNat 32 (P + 4)), x10, x11, x12, x13], []⟩) := by
      simp only [freedLoopBody]
      iterate 3 wstep
      simp only [hMu]
      iterate 15 wstep
      rw [hMf (P + s + 24) (by omega), haces]
      simp only [show ¬ pc0 - j - 1 ≤ a0 by omega, decide_false, Bool.false_eq_true, if_false]
      refine Runs.br_if_not (s := []) ?hs0 ?_
      case hs0 => rfl
      iterate 5 wstep
      have hcpb : (Mj.get! (pc0 - j - 1 + 2098624)).toNat < 10 := by
        rw [hMf _ (by omega)]; exact hcp _ (by omega)
      have hG' : (Mj.get! (P + 4 + (Mj.get! (pc0 - j - 1 + 2098624)).toNat)).toNat ≤
          (Mj.get! (pc0 - j - 1 + 2098688)).toNat := by
        rw [hMf (pc0 - j - 1 + 2098624) (by omega), hMf (pc0 - j - 1 + 2098688) (by omega)]
        rw [hMf _ (by have := hcp (pc0 - j - 1) (by omega); omega)]
        rw [show pc0 - j - 1 = pc0 - (j + 1) by omega]; exact hgj1.2
      generalize (Mj.get! (pc0 - j - 1 + 2098624)).toNat = xv at hcpb hG' ⊢
      have hyv := (Mj.get! (pc0 - j - 1 + 2098688)).toNat_lt
      generalize (Mj.get! (pc0 - j - 1 + 2098688)).toNat = yv at hG' hyv ⊢
      iterate 2 wstep
      have hzv := (Mj.get! (P + 4 + xv)).toNat_lt
      generalize (Mj.get! (P + 4 + xv)).toNat = zv at hG' hzv ⊢
      wstep
      simp only [hG', decide_true, if_true]
      refine Runs.br_if_taken (v := 1) (s := []) ?_ (by decide)
      rfl
    obtain ⟨sig, Mf, hfs, hff, hfu, hsig, hr⟩ := ih (j + 1) (by omega)
      (Mj.set! (P + 32) (u0 - UInt8.ofNat j - UInt8.ofNat 1)) (by simp [hMs])
      (fun a ha => by rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha), hMf a ha])
      (by rw [ByteArray.get!_set!_same _ _ _ (by omega)]; exact hun)
    refine ⟨sig, Mf, hfs, hff, hfu, hsig, ?_⟩
    rw [show pc0 - (j + 1) = pc0 - j - 1 by omega, show fl0 + (j + 1) = fl0 + j + 1 by omega] at hr
    exact RunsI.loop_again (np := 0) (nr := 0) (by rfl) hbody hr

/-! ## The merge block -/

def mergeBlock : List Instr :=
  [.local_get 2, .i32_const 1, .rel .i32 .eq, .br_if 0, .i32_const 2, .local_get 2, .local_get 2,
   .i32_const 2, .rel .i32 .le_u, .select, .local_set 6, .i32_const 2, .local_get 2, .local_get 2,
   .i32_const 2, .rel .i32 .ge_u, .select, .i32_const 1, .binop .i32 .sub, .local_set 5,
   .loop .empty mergeLoopBody, .local_get 6, .local_set 3]

theorem merge_block {σ} (env : Env σ) (st : Store σ) (P B13 d0 b0 m : Nat) (h0 ph : BitVec 32)
    (x0 x6 x7 x8 x9 x11 x12 : Val)
    (hP : B13 + 5 ≤ P) (hsz : P + 36 ≤ st.mem.size) (hsz2 : st.mem.size < 2 ^ 32) (hd0 : d0 ≤ 5)
    (hd1 : 1 ≤ d0) (hb0 : b0 < 64) (hm : m < d0) (hh : readLE st.mem P 4 = h0.toNat)
    (hg : ∀ i, i < m → (st.mem.get! (d0 - i + B13 - 2)).toNat = b0 + i + 1)
    (hx : 1 < d0 - m → (st.mem.get! (d0 - m + B13 - 2)).toNat ≠ b0 + m + 1) :
    ∃ Mf y6 y7, Mf.size = st.mem.size ∧ (∀ a, P + 4 ≤ a ∨ a < P → Mf.get! a = st.mem.get! a) ∧
      readLE Mf P 4 = (iterSub h0 ph m).toNat ∧
      ∀ rest r, Runs env rest
          ⟨{ st with mem := Mf }, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (d0 - m)),
            .i32 (BitVec.ofNat 32 (1 + m)), .i32 (BitVec.ofNat 32 (b0 + m)),
            .i32 (BitVec.ofNat 32 (d0 - m)), y6, y7, x8, x9, .i32 ph, x11, x12,
            .i32 (BitVec.ofNat 32 B13)], []⟩ r →
        Runs env (.block .empty mergeBlock :: rest)
          ⟨st, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 d0), .i32 (BitVec.ofNat 32 1),
            .i32 (BitVec.ofNat 32 b0), .i32 (BitVec.ofNat 32 1), x6, x7, x8, x9, .i32 ph, x11, x12,
            .i32 (BitVec.ofNat 32 B13)], []⟩ r := by
  by_cases h1 : d0 = 1
  · -- depth 1: the block is left at once
    subst h1
    obtain rfl : m = 0 := by omega
    refine ⟨st.mem, x6, x7, rfl, fun _ _ => rfl, hh, fun rest r hr => ?_⟩
    refine Runs.block_head (sig := .br 0) (c1 := ?mb1) (np := 0) (nr := 0) (by rfl) ?b ?k
    case b =>
      simp only [mergeBlock]
      iterate 3 wstep
      refine Runs.br_if_taken (v := 1) (s := []) ?_ (by decide)
      rfl
    case k => exact hr
  · obtain ⟨Mf, y7', hfs, hff, hfh, hloop⟩ := merge_loop env st P B13 d0 b0 m h0 ph st.mem x0 x8 x9
      x11 x12 hP hsz hsz2 hd0 hb0 hm hg hx (m - 0) 0 rfl (by omega) (by omega) st.mem x7 rfl
      (fun _ _ => rfl) hh
    refine ⟨Mf, .i32 (BitVec.ofNat 32 d0), y7', hfs, hff, hfh, fun rest r hr => ?_⟩
    rw [Nat.sub_zero, Nat.add_zero, Nat.add_zero] at hloop
    have hsel : (if decide (d0 ≤ 2) = true then Val.i32 2#32 else Val.i32 (BitVec.ofNat 32 d0)) =
        Val.i32 (BitVec.ofNat 32 d0) := by
      by_cases h2 : d0 ≤ 2
      · rw [if_pos (by simpa using h2), show d0 = 2 by omega]
      · rw [if_neg (by simpa using h2)]
    -- the block body up to the loop
    have hpre : ∀ r', Runs env (.loop .empty mergeLoopBody :: [.local_get 6, .local_set 3])
        ⟨st, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 d0), .i32 (BitVec.ofNat 32 1),
          .i32 (BitVec.ofNat 32 b0), .i32 (BitVec.ofNat 32 1), .i32 (BitVec.ofNat 32 d0), x7, x8, x9,
          .i32 ph, x11, x12, .i32 (BitVec.ofNat 32 B13)], []⟩ r' →
        Runs env mergeBlock
          ⟨st, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 d0), .i32 (BitVec.ofNat 32 1),
            .i32 (BitVec.ofNat 32 b0), .i32 (BitVec.ofNat 32 1), x6, x7, x8, x9, .i32 ph, x11, x12,
            .i32 (BitVec.ofNat 32 B13)], []⟩ r' := by
      intro r' hr'
      simp only [mergeBlock]
      iterate 3 wstep
      refine Runs.br_if_not (s := []) ?_ ?_
      · simp [h1]
      iterate 13 wstep
      simp only [show 2 ≤ d0 by omega, decide_true, if_true]
      iterate 3 wstep
      simp only [hsel]
      exact hr'
    by_cases hlast : 1 < d0 - m
    · simp only [hlast, if_true] at hloop
      refine Runs.block_head (np := 0) (nr := 0) (by rfl)
        (hpre _ (Runs.cons_abrupt hloop (by simp))) ?k
      exact hr
    · simp only [hlast, if_false] at hloop
      refine Runs.block_head (sig := .normal) (c1 := ?mb3) (np := 0) (nr := 0) (by rfl)
        (hpre _ (Runs.cons hloop ?tl)) ?k2
      case tl =>
        wstep; wstep
        exact Runs.nil _
      case k2 =>
        simp only [afterBlock]
        rw [show d0 - m = 1 by omega, show 1 + m = d0 by omega] at hr
        rw [show d0 - m = 1 by omega]
        exact hr

/-! ## The freed block -/

def freedBlock : List Instr :=
  [.local_get 11, .i32_const 1, .binop .i32 .sub, .local_tee 2, .local_get 1, .local_get 8,
   .binop .i32 .add, .local_tee 6, .load .i32 .w8 false ⟨0, 24⟩, .local_tee 7, .rel .i32 .le_s,
   .br_if 0, .local_get 2, .load .i32 .w8 false ⟨0, 2098688⟩, .local_get 9, .local_get 2,
   .load .i32 .w8 false ⟨0, 2098624⟩, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
   .rel .i32 .lt_u, .br_if 0, .loop .empty freedLoopBody]

theorem freed_block {σ} (env : Env σ) (st : Store σ) (P s b0 a0 fl0 f : Nat) (u0 : UInt8)
    (x0 x2 x4 x5 x6 x7 x10 x12 x13 : Val)
    (hP : 2098752 ≤ P) (hsz : P + 36 ≤ st.mem.size) (hsz2 : st.mem.size < 2 ^ 32) (hs : s < 4)
    (hb1 : 1 ≤ b0) (hb0 : b0 < 64) (hfl : fl0 + f < 256) (hf : f ≤ b0 - 1)
    (hcp : ∀ x, x < 64 → (st.mem.get! (x + 2098624)).toNat < 10)
    (haces : (st.mem.get! (P + s + 24)).toNat = a0)
    (hu : st.mem.get! (P + 32) = u0)
    (hG : ∀ j, j < f → a0 < b0 - 1 - j ∧
      (st.mem.get! (P + 4 + (st.mem.get! (b0 - 1 - j + 2098624)).toNat)).toNat ≤
        (st.mem.get! (b0 - 1 - j + 2098688)).toNat)
    (hx : ¬ (a0 < b0 - 1 - f ∧
      (st.mem.get! (P + 4 + (st.mem.get! (b0 - 1 - f + 2098624)).toNat)).toNat ≤
        (st.mem.get! (b0 - 1 - f + 2098688)).toNat)) :
    ∃ Mf, Mf.size = st.mem.size ∧ (∀ a, a ≠ P + 32 → Mf.get! a = st.mem.get! a) ∧
      Mf.get! (P + 32) = u0 - UInt8.ofNat f ∧
      ∀ rest r, Runs env rest
          ⟨{ st with mem := Mf }, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (b0 - 1 - f)),
            .i32 (BitVec.ofNat 32 (fl0 + f)), x4, x5, .i32 (BitVec.ofNat 32 (P + s)),
            .i32 (BitVec.ofNat 32 a0), .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (P + 4)), x10,
            .i32 (BitVec.ofNat 32 b0), x12, x13], []⟩ r →
        Runs env (.block .empty freedBlock :: rest)
          ⟨st, [x0, .i32 (BitVec.ofNat 32 P), x2, .i32 (BitVec.ofNat 32 fl0), x4, x5, x6, x7,
            .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (P + 4)), x10, .i32 (BitVec.ofNat 32 b0),
            x12, x13], []⟩ r := by
  have ha0 : a0 < 256 := haces ▸ (st.mem.get! (P + s + 24)).toNat_lt
  -- the entry: compute `prevCard`, load `aces[suit]`, first check
  have hentry : ∀ r', Runs env (.br_if 0 :: (freedBlock.drop 12))
      ⟨st, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (b0 - 1)),
        .i32 (BitVec.ofNat 32 fl0), x4, x5, .i32 (BitVec.ofNat 32 (P + s)),
        .i32 (BitVec.ofNat 32 a0), .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (P + 4)), x10,
        .i32 (BitVec.ofNat 32 b0), x12, x13],
        [.i32 (if decide (b0 - 1 ≤ a0) = true then 1 else 0)]⟩ r' →
      Runs env freedBlock
        ⟨st, [x0, .i32 (BitVec.ofNat 32 P), x2, .i32 (BitVec.ofNat 32 fl0), x4, x5, x6, x7,
          .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (P + 4)), x10, .i32 (BitVec.ofNat 32 b0),
          x12, x13], []⟩ r' := by
    intro r' hr'
    simp only [freedBlock]
    iterate 9 wstep
    rw [haces]
    iterate 2 wstep
    exact hr'
  have hcp0 := hcp (b0 - 1) (by omega)
  -- the second check, after the first one passed
  have hsecond : a0 < b0 - 1 → ∀ r', Runs env (.br_if 0 :: [.loop .empty freedLoopBody])
      ⟨st, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (b0 - 1)),
        .i32 (BitVec.ofNat 32 fl0), x4, x5, .i32 (BitVec.ofNat 32 (P + s)),
        .i32 (BitVec.ofNat 32 a0), .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (P + 4)), x10,
        .i32 (BitVec.ofNat 32 b0), x12, x13],
        [.i32 (if decide ((st.mem.get! (b0 - 1 + 2098688)).toNat <
            (st.mem.get! (P + 4 + (st.mem.get! (b0 - 1 + 2098624)).toNat)).toNat) = true
          then 1 else 0)]⟩ r' →
      Runs env freedBlock
        ⟨st, [x0, .i32 (BitVec.ofNat 32 P), x2, .i32 (BitVec.ofNat 32 fl0), x4, x5, x6, x7,
          .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (P + 4)), x10, .i32 (BitVec.ofNat 32 b0),
          x12, x13], []⟩ r' := by
    intro hlt r' hr'
    apply hentry
    refine Runs.br_if_not (s := []) ?_ ?_
    · simp [show ¬ b0 - 1 ≤ a0 by omega]
    simp only [freedBlock, List.drop]
    iterate 8 wstep
    exact hr'
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨st.mem, rfl, fun _ _ => rfl, by rw [hu, show UInt8.ofNat 0 = 0 from rfl, UInt8.sub_zero], fun rest r hr => ?_⟩
    simp only [Nat.sub_zero, Nat.add_zero] at hr hx
    by_cases ha : b0 - 1 ≤ a0
    · refine Runs.block_head (np := 0) (nr := 0) (by rfl)
        (hentry _ (Runs.br_if_taken (v := 1) (s := []) (by simp [ha]) (by decide))) ?_
      exact hr
    · have hlt : (st.mem.get! (b0 - 1 + 2098688)).toNat <
          (st.mem.get! (P + 4 + (st.mem.get! (b0 - 1 + 2098624)).toNat)).toNat := by
        have := hx; simp only [show a0 < b0 - 1 by omega, true_and, Nat.not_le] at this
        exact this
      refine Runs.block_head (np := 0) (nr := 0) (by rfl)
        (hsecond (by omega) _ (Runs.br_if_taken (v := 1) (s := []) (by simp [hlt]) (by decide))) ?_
      exact hr
  · have hg0 := hG 0 (by omega)
    simp only [Nat.sub_zero] at hg0
    obtain ⟨sig, Mf, hfs, hff, hfu, hsig, hloop⟩ := freed_loop env st P s (b0 - 1) a0 fl0 f u0
      st.mem x0 x4 x5 (.i32 (BitVec.ofNat 32 s)) x10 (.i32 (BitVec.ofNat 32 b0)) x12 x13 hP hsz hsz2
      hs (by omega) hfl hf hcp haces hG hx (f - 1) 0 (by omega) st.mem rfl (fun _ _ => rfl)
      (by rw [hu, show UInt8.ofNat 0 = 0 from rfl, UInt8.sub_zero])
    refine ⟨Mf, hfs, hff, hfu, fun rest r hr => ?_⟩
    rw [Nat.sub_zero, Nat.add_zero] at hloop
    have hrun : ∀ r', Runs env [.loop .empty freedLoopBody]
        ⟨st, [x0, .i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 (b0 - 1)),
          .i32 (BitVec.ofNat 32 fl0), x4, x5, .i32 (BitVec.ofNat 32 (P + s)),
          .i32 (BitVec.ofNat 32 a0), .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (P + 4)), x10,
          .i32 (BitVec.ofNat 32 b0), x12, x13], []⟩ r' →
        Runs env freedBlock
          ⟨st, [x0, .i32 (BitVec.ofNat 32 P), x2, .i32 (BitVec.ofNat 32 fl0), x4, x5, x6, x7,
            .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (P + 4)), x10, .i32 (BitVec.ofNat 32 b0),
            x12, x13], []⟩ r' := by
      intro r' hr'
      refine hsecond (by omega) _ (Runs.br_if_not (s := []) ?_ hr')
      simp [show ¬ (st.mem.get! (b0 - 1 + 2098688)).toNat <
          (st.mem.get! (P + 4 + (st.mem.get! (b0 - 1 + 2098624)).toNat)).toNat by omega]
    rcases hsig with rfl | rfl
    · exact Runs.block_head (np := 0) (nr := 0) (by rfl) (hrun _ (Runs.cons hloop (Runs.nil _))) hr
    · exact Runs.block_head (np := 0) (nr := 0) (by rfl) (hrun _ (Runs.cons_abrupt hloop (by simp))) hr

/-! ## The whole function -/

/-- The `busyAces` update. -/
def busyInstrs : List Instr :=
  [.local_get 2, .local_get 7, .rel .i32 .eq,
   .if_ .empty [.local_get 1, .local_get 1, .load .i32 .w8 false ⟨0, 34⟩, .i32_const 1, .local_get 8,
     .binop .i32 .shl, .binop .i32 .or, .store .i32 .w8 ⟨0, 34⟩] []]


/-- The outer block's body. -/
def body1 : List Instr :=
  match SolverCode.func2.body with
  | .block _ b :: _ => b
  | _ => []

/-- The inner (value-producing) block's body. -/
def body2 : List Instr :=
  match body1 with
  | .block _ b :: _ => b
  | _ => []

/-- The inner block after the `busyAces` update: the two lone-king checks and
the lone-king branch. -/
def rest2 : List Instr := body2.drop 45

/-- The new `busyAces` byte as the wasm computes it. -/
def busyVal (x : UInt8) (s : Nat) : UInt8 :=
  UInt8.ofNat (BitVec.ofNat 32 x.toNat ||| 1#32 <<< s).toNat

theorem prefix_runs {σ} (env : Env σ) (st : Store σ) (P pile d0 b0 m f a0 : Nat) (u0 : UInt8)
    (hP : 2098812 ≤ P) (hsz : P + 36 ≤ st.mem.size) (hsz2 : st.mem.size < 2 ^ 32) (hpile : pile < 10)
    (hdep : (st.mem.get! (P + 4 + pile)).toNat = d0) (hd1 : 1 ≤ d0) (hd5 : d0 ≤ 5)
    (hb : (st.mem.get! (pile * 5 + 2098752 + d0 - 1)).toNat = b0) (hb1 : 1 ≤ b0) (hb64 : b0 < 64)
    (hm : m < d0)
    (hg : ∀ i, i < m → (st.mem.get! (d0 - i + (pile * 5 + 2098752) - 2)).toNat = b0 + i + 1)
    (hx : 1 < d0 - m → (st.mem.get! (d0 - m + (pile * 5 + 2098752) - 2)).toNat ≠ b0 + m + 1)
    (hcp : ∀ x, x < 64 → (st.mem.get! (x + 2098624)).toNat < 10)
    (haces : (st.mem.get! (P + b0 / 16 + 24)).toNat = a0)
    (hu : st.mem.get! (P + 32) = u0)
    (hf : f ≤ b0 - 1)
    (hG : ∀ j, j < f → a0 < b0 - 1 - j ∧
      (st.mem.get! (P + 4 + (st.mem.get! (b0 - 1 - j + 2098624)).toNat)).toNat ≤
        (st.mem.get! (b0 - 1 - j + 2098688)).toNat)
    (hfx : ¬ (a0 < b0 - 1 - f ∧
      (st.mem.get! (P + 4 + (st.mem.get! (b0 - 1 - f + 2098624)).toNat)).toNat ≤
        (st.mem.get! (b0 - 1 - f + 2098688)).toNat)) :
    ∃ Mb, Mb.size = st.mem.size ∧ (∀ a, a < P ∨ P + 36 ≤ a → Mb.get! a = st.mem.get! a) ∧
      readLE Mb P 4 = (iterSub (BitVec.ofNat 32 (readLE st.mem P 4))
        (BitVec.ofNat 32 (readLE st.mem (pile * 4 + 1296) 4)) m).toNat ∧
      (∀ k, 4 ≤ k → k < 36 → k ≠ 32 → k ≠ 34 → Mb.get! (P + k) = st.mem.get! (P + k)) ∧
      Mb.get! (P + 32) = u0 - UInt8.ofNat f ∧
      Mb.get! (P + 34) = (if b0 - 1 - f = a0 then busyVal (st.mem.get! (P + 34)) (b0 / 16)
        else st.mem.get! (P + 34)) ∧
      ∀ r, Runs env rest2
          ⟨{ st with mem := Mb }, [.i32 (BitVec.ofNat 32 pile), .i32 (BitVec.ofNat 32 P),
            .i32 (BitVec.ofNat 32 (b0 - 1 - f)), .i32 (BitVec.ofNat 32 (1 + m + f)),
            .i32 (BitVec.ofNat 32 (b0 + m)), .i32 (BitVec.ofNat 32 (d0 - m)),
            .i32 (BitVec.ofNat 32 (P + b0 / 16)), .i32 (BitVec.ofNat 32 a0),
            .i32 (BitVec.ofNat 32 (b0 / 16)), .i32 (BitVec.ofNat 32 (P + 4)),
            .i32 (BitVec.ofNat 32 (readLE st.mem (pile * 4 + 1296) 4)), .i32 (BitVec.ofNat 32 b0),
            .i32 (BitVec.ofNat 32 (P + 4 + pile)), .i32 (BitVec.ofNat 32 (pile * 5 + 2098752))], []⟩ r →
        Runs env body2
          ⟨st, [.i32 (BitVec.ofNat 32 pile), .i32 (BitVec.ofNat 32 P), .i32 0, .i32 0, .i32 0, .i32 0,
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], []⟩ r := by
  have hs4 : b0 / 16 < 4 := by omega
  have ha0 : a0 < 256 := haces ▸ (st.mem.get! (P + b0 / 16 + 24)).toNat_lt
  have hrd : readLE st.mem P 4 < 2 ^ 32 := readLE_lt _ _ _
  obtain ⟨Mm, y6, y7, hMs, hMf, hMh, hmb⟩ := merge_block env st P (pile * 5 + 2098752) d0 b0 m
    (BitVec.ofNat 32 (readLE st.mem P 4)) (BitVec.ofNat 32 (readLE st.mem (pile * 4 + 1296) 4))
    (.i32 (BitVec.ofNat 32 pile)) (.i32 0) (.i32 0) (.i32 (BitVec.ofNat 32 (b0 / 16)))
    (.i32 (BitVec.ofNat 32 (P + 4))) (.i32 (BitVec.ofNat 32 b0)) (.i32 (BitVec.ofNat 32 (P + 4 + pile)))
    (by omega) hsz hsz2 hd5 hd1 hb64 hm (by rw [toNat_ofNat32, Nat.mod_eq_of_lt hrd]) hg hx
  have hfr := freed_block env { st with mem := Mm } P (b0 / 16) b0 a0 (1 + m) f u0
    (.i32 (BitVec.ofNat 32 pile)) (.i32 (BitVec.ofNat 32 (d0 - m))) (.i32 (BitVec.ofNat 32 (b0 + m)))
    (.i32 (BitVec.ofNat 32 (d0 - m))) y6 y7 (.i32 (BitVec.ofNat 32 (readLE st.mem (pile * 4 + 1296) 4)))
    (.i32 (BitVec.ofNat 32 (P + 4 + pile))) (.i32 (BitVec.ofNat 32 (pile * 5 + 2098752)))
    (by omega) (by simpa [hMs] using hsz) (by simpa [hMs] using hsz2) hs4 hb1 hb64 (by omega) hf
    (fun x hx => by simp only; rw [hMf _ (by omega)]; exact hcp x hx)
    (by simp only; rw [hMf _ (by omega)]; exact haces)
    (by simp only; rw [hMf _ (by omega)]; exact hu)
    (fun j hj => by
      simp only
      have := hcp (b0 - 1 - j) (by omega)
      rw [hMf (b0 - 1 - j + 2098624) (by omega), hMf (b0 - 1 - j + 2098688) (by omega),
        hMf (P + 4 + _) (by omega)]
      exact hG j hj)
    (by
      simp only
      have := hcp (b0 - 1 - f) (by omega)
      rw [hMf (b0 - 1 - f + 2098624) (by omega), hMf (b0 - 1 - f + 2098688) (by omega),
        hMf (P + 4 + _) (by omega)]
      exact hfx)
  obtain ⟨Mfr, hFs, hFf, hFu, hfb⟩ := hfr
  simp only at hFs hFf hFu hfb
  -- the run up to (and including) the `busyAces` update, for a given memory after it
  have hrun : ∀ (Mb : ByteArray), (∀ r', Runs env (busyInstrs ++ rest2) ⟨{ st with mem := Mfr },
        [.i32 (BitVec.ofNat 32 pile), .i32 (BitVec.ofNat 32 P),
          .i32 (BitVec.ofNat 32 (b0 - 1 - f)), .i32 (BitVec.ofNat 32 (1 + m + f)),
          .i32 (BitVec.ofNat 32 (b0 + m)), .i32 (BitVec.ofNat 32 (d0 - m)),
          .i32 (BitVec.ofNat 32 (P + b0 / 16)), .i32 (BitVec.ofNat 32 a0),
          .i32 (BitVec.ofNat 32 (b0 / 16)), .i32 (BitVec.ofNat 32 (P + 4)),
          .i32 (BitVec.ofNat 32 (readLE st.mem (pile * 4 + 1296) 4)), .i32 (BitVec.ofNat 32 b0),
          .i32 (BitVec.ofNat 32 (P + 4 + pile)), .i32 (BitVec.ofNat 32 (pile * 5 + 2098752))], []⟩ r' →
        Runs env body2 ⟨st, [.i32 (BitVec.ofNat 32 pile), .i32 (BitVec.ofNat 32 P), .i32 0, .i32 0,
          .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], []⟩ r') := by
    intro _ r' hr'
    simp only [body2, body1, SolverCode.func2]
    iterate 10 wstep
    simp only [hdep]
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl)
    · simp (disch := omega) [ofNat_eq_zero32]; omega
    · exact Runs.nil _
    simp only [afterBlock]
    iterate 19 wstep
    rw [hb]
    iterate 9 wstep
    apply hmb
    apply hfb
    exact hr'
  have hFr : ∀ a, a < P ∨ P + 4 ≤ a → a ≠ P + 32 → Mfr.get! a = st.mem.get! a := fun a h1 h2 => by
    rw [hFf a h2, hMf a (by omega)]
  have hFh : readLE Mfr P 4 = readLE Mm P 4 :=
    readLE_congr fun j hj => hFf _ (by omega)
  by_cases hbusy : b0 - 1 - f = a0
  · refine ⟨Mfr.set! (P + 34) (busyVal (Mfr.get! (P + 34)) (b0 / 16)), by simp [hFs, hMs],
      fun a ha => by rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), hFr a (by omega) (by omega)],
      by rw [readLE_set!_out (by omega), hFh, hMh],
      fun k hk1 hk2 hk3 hk4 => by
        rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), hFr _ (by omega) (by omega)],
      by rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), hFu],
      by rw [ByteArray.get!_set!_same _ _ _ (by omega), if_pos hbusy, hFr _ (by omega) (by omega)],
      fun r hr => hrun Mfr r ?_⟩
    simp only [busyInstrs, List.cons_append, List.nil_append]
    iterate 3 wstep
    simp only [hbusy, decide_true, if_true]
    apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl (by decide)
    · iterate 8 wstep
      exact Runs.nil _
    simp only [afterBlock]
    unfold busyVal at hr
    rw [hbusy] at hr
    exact hr
  · refine ⟨Mfr, by simp [hFs, hMs], fun a ha => hFr a (by omega) (by omega),
      by rw [hFh, hMh], fun k hk1 hk2 hk3 hk4 => hFr _ (by omega) (by omega), hFu,
      by rw [if_neg hbusy, hFr _ (by omega) (by omega)], fun r hr => hrun Mfr r ?_⟩
    simp only [busyInstrs, List.cons_append, List.nil_append]
    iterate 3 wstep
    simp only [hbusy, decide_false, Bool.false_eq_true, if_false]
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
    simp only [afterBlock]
    exact hr

/-! ## Bridges between the wasm values and the Lean model -/

open Solver in

theorem iterSub_eq (h ph : UInt32) : ∀ m, iterSub h.toBitVec ph.toBitVec m = (h - UInt32.ofNat m * ph).toBitVec := by
  intro m
  induction m with
  | zero => simp [iterSub]
  | succ m ih =>
    simp only [iterSub, ih]
    rw [← UInt32.toBitVec_sub]
    congr 1
    rw [UInt32.ofNat_add]
    grind

set_option maxRecDepth 100000 in
theorem busyVal_all : ∀ n, n < 256 → ∀ s, s < 4 →
    busyVal (UInt8.ofNat n) s = UInt8.ofNat n ||| (1 : UInt8) <<< UInt8.ofNat s := by
  decide

end Wasm.CleanupSim