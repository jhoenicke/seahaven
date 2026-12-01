import Seahaven.Webassembly.Code
import Seahaven.Webassembly.Relations
import Seahaven.Webassembly.Tactics
import Seahaven.SolverRealSpec
import Seahaven.Webassembly.CleanupGuards

/-!
# `cleanupPile` refines `Solver.cleanupPile`

The locals of the wasm function are `p pile fk ph depth flute card suit prev row`
(`Code.L1`); each holds the `toNat` of the Lean variable of the same name.  `cl` lists them.

The Lean side is `SolverRealSpec.cleanupPile_nonempty_eq`: the merge loop runs `m` times
and the freed loop `f` times.  The wasm loops test their guards first, so they run exactly
as often (`merge_loop`, `freed_loop`).
-/

namespace Seahaven.Webassembly.CleanupPileSim

open Wasm Solver Layout Code Asm

/-- The locals of `cleanupPile`. -/
def cl (P pile fk ph d fl c s v : Nat) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile), .i32 (BitVec.ofNat 32 fk),
   .i32 (BitVec.ofNat 32 ph), .i32 (BitVec.ofNat 32 d), .i32 (BitVec.ofNat 32 fl),
   .i32 (BitVec.ofNat 32 c), .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 v),
   .i32 (BitVec.ofNat 32 (pile * 5))]

/-- The memory after `hash -= ph` on the position at `P`. -/
def subHash (M : ByteArray) (P ph : Nat) : ByteArray :=
  writeLE M P 4 (BitVec.ofNat 32 (readLE M P 4) - BitVec.ofNat 32 ph).toNat

/-! ## The merge loop -/

/-- One merge step: the guard holds, `hash -= ph`, `depth -= 1`, `flute += 1`, `card += 1`. -/
theorem merge_iter {σ} (env : Env σ) (st : Store σ) (Mi : ByteArray)
    (P pile fk ph D F C s v : Nat)
    (hs : Mi.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hpile : pile < 10) (hD1 : 1 < D) (hD : D ≤ 5) (hF : F < 10) (hC : C < 250)
    (hrd : (Mi.get! (pile * 5 + D + 2098750)).toNat = C + 1) :
    Runs env cleanupMerge ⟨{ st with mem := Mi }, cl P pile fk ph D F C s v, []⟩
      (.br 0, ⟨{ st with mem := subHash Mi P ph }, cl P pile fk ph (D - 1) (F + 1) (C + 1) s v, []⟩) := by
  simp only [cleanupMerge, cl, asm, List.cons_append, List.nil_append, Nat.reduceSub]
  iterate 3 hstep
  simp only [show ¬ D ≤ 1 by omega, decide_false, Bool.false_eq_true, if_false]
  refine Runs.br_if_not rfl ?_
  iterate 10 hstep
  simp only [hrd, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
  refine Runs.br_if_not rfl ?_
  iterate 22 hstep
  exact Runs.br_head _

/-- The merge loop stops: the pile is down to one card, or the card below does not continue
the flute. -/
theorem merge_exit {σ} (env : Env σ) (st : Store σ) (Mi : ByteArray)
    (P pile fk ph D F C s v : Nat)
    (hs : Mi.size = 2162688) (hpile : pile < 10) (hD : D ≤ 5) (hC : C < 250)
    (hx : 1 < D → (Mi.get! (pile * 5 + D + 2098750)).toNat ≠ C + 1) :
    Runs env cleanupMerge ⟨{ st with mem := Mi }, cl P pile fk ph D F C s v, []⟩
      (.br 1, ⟨{ st with mem := Mi }, cl P pile fk ph D F C s v, []⟩) := by
  simp only [cleanupMerge, cl, asm, List.cons_append, List.nil_append, Nat.reduceSub]
  iterate 3 hstep
  by_cases hD1 : D ≤ 1
  · simp only [hD1, decide_true, if_true]
    exact Runs.br_if_taken rfl (by decide)
  · simp only [hD1, decide_false, Bool.false_eq_true, if_false]
    refine Runs.br_if_not rfl ?_
    iterate 10 hstep
    simp only [ne_eq, hx (by omega), not_false_eq_true, decide_true, if_true]
    exact Runs.br_if_taken rfl (by decide)

theorem ofNat_toNat32 (x : UInt32) : BitVec.ofNat 32 x.toNat = x.toBitVec := by
  rw [UInt32.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `hash -= ph` once more. -/
theorem sub_step (H PH : UInt32) (i : Nat) :
    (BitVec.ofNat 32 (H - UInt32.ofNat i * PH).toNat - BitVec.ofNat 32 PH.toNat).toNat =
      (H - UInt32.ofNat (i + 1) * PH).toNat := by
  rw [ofNat_toNat32, ofNat_toNat32, ← UInt32.toBitVec_sub, ← UInt32.toNat]
  congr 1
  rw [UInt32.ofNat_add]
  grind

theorem subHash_size (M : ByteArray) (P ph : Nat) : (subHash M P ph).size = M.size := by
  simp [subHash]

theorem subHash_get (M : ByteArray) (P ph a : Nat) (h : P + 4 ≤ a ∨ a < P) :
    (subHash M P ph).get! a = M.get! a :=
  writeLE_get!_outside (by omega)

theorem subHash_read (M : ByteArray) (P : Nat) (H PH : UInt32) (i : Nat)
    (hsz : P + 4 ≤ M.size) (h : readLE M P 4 = (H - UInt32.ofNat i * PH).toNat) :
    readLE (subHash M P PH.toNat) P 4 = (H - UInt32.ofNat (i + 1) * PH).toNat := by
  simp only [subHash]
  rw [readLE_writeLE_four hsz, h, sub_step]
  exact Nat.mod_eq_of_lt (UInt32.toNat_lt _)

/-- The merge loop runs `m` steps: the guard holds before each and fails after the last.
Memory: only the hash bytes change. -/
theorem merge_loop {σ} (env : Env σ) (st : Store σ) (M0 : ByteArray) (H0 PH : UInt32)
    (P pile fk d B s v m : Nat)
    (hs : M0.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hpile : pile < 10) (hd5 : d ≤ 5) (hB : B < 64) (hm : m < d)
    (hg : ∀ i, i < m → (M0.get! (pile * 5 + (d - i) + 2098750)).toNat = B + i + 1)
    (hx : 1 < d - m → (M0.get! (pile * 5 + (d - m) + 2098750)).toNat ≠ B + m + 1) :
    ∀ n i, m - i = n → i ≤ m → ∀ Mi : ByteArray, Mi.size = M0.size →
      (∀ a, P + 4 ≤ a ∨ a < P → Mi.get! a = M0.get! a) →
      readLE Mi P 4 = (H0 - UInt32.ofNat i * PH).toNat →
      ∃ Mf : ByteArray, Mf.size = M0.size ∧ (∀ a, P + 4 ≤ a ∨ a < P → Mf.get! a = M0.get! a) ∧
        readLE Mf P 4 = (H0 - UInt32.ofNat m * PH).toNat ∧
        RunsI env (.loop .empty cleanupMerge)
          ⟨{ st with mem := Mi }, cl P pile fk PH.toNat (d - i) (1 + i) (B + i) s v, []⟩
          (.br 0, ⟨{ st with mem := Mf }, cl P pile fk PH.toNat (d - m) (1 + m) (B + m) s v, []⟩) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi Mi hMs hMf hMh
    obtain rfl : i = m := by omega
    refine ⟨Mi, hMs, hMf, hMh, ?_⟩
    refine RunsI.of_eq (RunsI.loop_out (np := 0) (nr := 0) (k := 0) rfl
      (merge_exit env st Mi P pile fk PH.toNat (d - i) (1 + i) (B + i) s v (by omega) hpile
        (by omega) (by omega) fun h => ?_)) rfl
    rw [hMf _ (Or.inr (by omega))]; exact hx h
  | succ n ih =>
    intro i hn hi Mi hMs hMf hMh
    have hrd : (Mi.get! (pile * 5 + (d - i) + 2098750)).toNat = B + i + 1 := by
      rw [hMf _ (Or.inr (by omega))]; exact hg i (by omega)
    have hd1 : 1 < d - i := by omega
    have hstep := merge_iter env st Mi P pile fk PH.toNat (d - i) (1 + i) (B + i) s v (by omega) hP
      hPs hpile hd1 (by omega) (by omega) (by omega) hrd
    obtain ⟨Mf, hfs, hff, hfh, hrun⟩ := ih (i + 1) (by omega) (by omega) (subHash Mi P PH.toNat)
      (by rw [subHash_size, hMs]) (fun a ha => by rw [subHash_get _ _ _ _ ha]; exact hMf a ha)
      (subHash_read Mi P H0 PH i (by omega) hMh)
    refine ⟨Mf, hfs, hff, hfh, RunsI.loop_again (np := 0) (nr := 0) rfl hstep ?_⟩
    rw [show d - i - 1 = d - (i + 1) by omega, show 1 + i + 1 = 1 + (i + 1) by omega,
      show B + i + 1 = B + (i + 1) by omega] at *
    exact hrun

/-! ## The freed loop -/

/-- One freed step: `flute += 1`, `prev -= 1`, `usedSpace -= 1`. -/
theorem freed_iter {σ} (env : Env σ) (st : Store σ) (Mj : ByteArray)
    (P pile fk ph D F C S V : Nat)
    (hs : Mj.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hpile : pile < 10) (hD : D ≤ 5) (hF : F < 250) (hC : C < 250) (hS : S < 4) (hV : V < 64)
    (hph : ph < 2 ^ 32) (hfk : fk < 2 ^ 32)
    (hA : (Mj.get! (P + S + 24)).toNat < V)
    (hcp : (Mj.get! (V + 2098624)).toNat < 10)
    (hG : (Mj.get! (P + (Mj.get! (V + 2098624)).toNat + 4)).toNat ≤ (Mj.get! (V + 2098688)).toNat) :
    Runs env cleanupFreed ⟨{ st with mem := Mj }, cl P pile fk ph D F C S V, []⟩
      (.br 0, ⟨{ st with mem := Mj.set! (P + 32) (Mj.get! (P + 32) - 1) },
        cl P pile fk ph D (F + 1) C S (V - 1), []⟩) := by
  simp only [cleanupFreed, cl, asm, List.cons_append, List.nil_append]
  iterate 6 hstep
  simp only [show ¬ V ≤ (Mj.get! (P + S + 24)).toNat by omega, decide_false, Bool.false_eq_true,
    if_false]
  refine Runs.br_if_not rfl ?_
  iterate 8 hstep
  simp only [show ¬ (Mj.get! (V + 2098688)).toNat < (Mj.get! (P + (Mj.get! (V + 2098624)).toNat + 4)).toNat
    by omega, decide_false, Bool.false_eq_true, if_false]
  refine Runs.br_if_not rfl ?_
  iterate 18 hstep
  exact Runs.br_head _

/-- The freed loop stops: the predecessor is not above the foundation, or still in its pile. -/
theorem freed_exit {σ} (env : Env σ) (st : Store σ) (Mj : ByteArray)
    (P pile fk ph D F C S V : Nat)
    (hs : Mj.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hS : S < 4) (hV : V < 64)
    (hcp : (Mj.get! (V + 2098624)).toNat < 10)
    (hx : ¬ ((Mj.get! (P + S + 24)).toNat < V ∧
      (Mj.get! (P + (Mj.get! (V + 2098624)).toNat + 4)).toNat ≤ (Mj.get! (V + 2098688)).toNat)) :
    Runs env cleanupFreed ⟨{ st with mem := Mj }, cl P pile fk ph D F C S V, []⟩
      (.br 1, ⟨{ st with mem := Mj }, cl P pile fk ph D F C S V, []⟩) := by
  simp only [cleanupFreed, cl, asm, List.cons_append, List.nil_append]
  iterate 6 hstep
  by_cases hA : V ≤ (Mj.get! (P + S + 24)).toNat
  · simp only [hA, decide_true, if_true]
    exact Runs.br_if_taken rfl (by decide)
  · simp only [hA, decide_false, Bool.false_eq_true, if_false]
    refine Runs.br_if_not rfl ?_
    iterate 8 hstep
    have hlt : (Mj.get! (V + 2098688)).toNat <
        (Mj.get! (P + (Mj.get! (V + 2098624)).toNat + 4)).toNat := by omega
    simp only [hlt, decide_true, if_true]
    exact Runs.br_if_taken rfl (by decide)

theorem u8_sub_succ (u : UInt8) (j : Nat) : u - UInt8.ofNat j - 1 = u - UInt8.ofNat (j + 1) := by
  rw [UInt8.ofNat_add]; grind

/-- The freed loop runs `f` steps.  Memory: only `usedSpace` changes, relative to `M1`. -/
theorem freed_loop {σ} (env : Env σ) (st : Store σ) (M1 : ByteArray) (u : UInt8)
    (P pile fk ph D F0 C S B f : Nat)
    (hs : M1.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hpile : pile < 10) (hD : D ≤ 5) (hF0 : F0 < 10) (hC : C < 250) (hS : S < 4)
    (hB1 : 1 ≤ B) (hB : B < 64) (hf : f ≤ B - 1) (hph : ph < 2 ^ 32) (hfk : fk < 2 ^ 32)
    (hcp : ∀ x, x < 64 → (M1.get! (x + 2098624)).toNat < 10)
    (hG : ∀ j, j < f → (M1.get! (P + S + 24)).toNat < B - 1 - j ∧
      (M1.get! (P + (M1.get! (B - 1 - j + 2098624)).toNat + 4)).toNat ≤
        (M1.get! (B - 1 - j + 2098688)).toNat)
    (hx : ¬ ((M1.get! (P + S + 24)).toNat < B - 1 - f ∧
      (M1.get! (P + (M1.get! (B - 1 - f + 2098624)).toNat + 4)).toNat ≤
        (M1.get! (B - 1 - f + 2098688)).toNat)) :
    ∀ n j, f - j = n → j ≤ f → ∀ Mj : ByteArray, Mj.size = M1.size →
      (∀ a, a ≠ P + 32 → Mj.get! a = M1.get! a) → Mj.get! (P + 32) = u - UInt8.ofNat j →
      ∃ Mf : ByteArray, Mf.size = M1.size ∧ (∀ a, a ≠ P + 32 → Mf.get! a = M1.get! a) ∧
        Mf.get! (P + 32) = u - UInt8.ofNat f ∧
        RunsI env (.loop .empty cleanupFreed)
          ⟨{ st with mem := Mj }, cl P pile fk ph D (F0 + j) C S (B - 1 - j), []⟩
          (.br 0, ⟨{ st with mem := Mf }, cl P pile fk ph D (F0 + f) C S (B - 1 - f), []⟩) := by
  intro n
  induction n with
  | zero =>
    intro j hn hj Mj hMs hMf hMu
    obtain rfl : j = f := by omega
    refine ⟨Mj, hMs, hMf, hMu, ?_⟩
    have e1 := hMf (P + S + 24) (by omega)
    have e2 := hMf (B - 1 - j + 2098624) (by omega)
    have e3 := hMf (B - 1 - j + 2098688) (by omega)
    have e4 := hMf (P + (M1.get! (B - 1 - j + 2098624)).toNat + 4)
      (by have := hcp (B - 1 - j) (by omega); omega)
    refine RunsI.of_eq (RunsI.loop_out (np := 0) (nr := 0) (k := 0) rfl
      (freed_exit env st Mj P pile fk ph D (F0 + j) C S (B - 1 - j) (by omega) hP hPs hS
        (by omega) (by rw [e2]; exact hcp _ (by omega)) ?_)) rfl
    rw [e1, e2, e3, e4]; exact hx
  | succ n ih =>
    intro j hn hj Mj hMs hMf hMu
    obtain ⟨hA, hG'⟩ := hG j (by omega)
    have e1 := hMf (P + S + 24) (by omega)
    have e2 := hMf (B - 1 - j + 2098624) (by omega)
    have e3 := hMf (B - 1 - j + 2098688) (by omega)
    have e4 := hMf (P + (M1.get! (B - 1 - j + 2098624)).toNat + 4)
      (by have := hcp (B - 1 - j) (by omega); omega)
    have hstep := freed_iter env st Mj P pile fk ph D (F0 + j) C S (B - 1 - j) (by omega) hP hPs
      hpile hD (by omega) hC hS (by omega) hph hfk (by rw [e1]; exact hA)
      (by rw [e2]; exact hcp _ (by omega)) (by rw [e2, e3, e4]; exact hG')
    obtain ⟨Mf, hfs, hff, hfu, hrun⟩ := ih (j + 1) (by omega) (by omega)
      (Mj.set! (P + 32) (Mj.get! (P + 32) - 1)) (by simp [hMs])
      (fun a ha => by rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha)]; exact hMf a ha)
      (by rw [ByteArray.get!_set!_same _ _ _ (by omega), hMu, u8_sub_succ])
    refine ⟨Mf, hfs, hff, hfu, RunsI.loop_again (np := 0) (nr := 0) rfl hstep ?_⟩
    rw [show F0 + j + 1 = F0 + (j + 1) by omega, show B - 1 - j - 1 = B - 1 - (j + 1) by omega]
    exact hrun

/-! ## Straight-line pieces -/

/-- The locals on entry: the two parameters, then zeros. -/
def l0 (P pile : Nat) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile), .i32 (BitVec.ofNat 32 0),
   .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0),
   .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0),
   .i32 (BitVec.ofNat 32 0)]

/-- The locals after the prefix. -/
def l1 (P pile ph d : Nat) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile), .i32 (BitVec.ofNat 32 65535),
   .i32 (BitVec.ofNat 32 ph), .i32 (BitVec.ofNat 32 d), .i32 (BitVec.ofNat 32 1),
   .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0),
   .i32 (BitVec.ofNat 32 0)]

theorem pre_runs {σ} (env : Env σ) (st : Store σ) (P pile : Nat)
    (hs : st.mem.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hpile : pile < 10) :
    Runs env cleanupPre ⟨st, l0 P pile, []⟩
      (.normal, ⟨st, l1 P pile (readLE st.mem (pile * 4 + 1296) 4)
        (st.mem.get! (P + pile + 4)).toNat, []⟩) := by
  simp only [cleanupPre, l0, l1, asm]
  iterate 14 hstep
  exact Runs.nil _

theorem top_runs {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P pile ph d : Nat)
    (hs : M.size = 2162688) (hpile : pile < 10) (hd1 : 1 ≤ d) (hd5 : d ≤ 5) (hph : ph < 2 ^ 32)
    (hB1 : 1 ≤ (M.get! (pile * 5 + d + 2098751)).toNat) :
    Runs env cleanupTop ⟨{ st with mem := M }, l1 P pile ph d, []⟩
      (.normal, ⟨{ st with mem := M }, cl P pile 65535 ph d 1 (M.get! (pile * 5 + d + 2098751)).toNat
        ((M.get! (pile * 5 + d + 2098751)).toNat / 16)
        ((M.get! (pile * 5 + d + 2098751)).toNat - 1), []⟩) := by
  have hB := UInt8.toNat_lt (M.get! (pile * 5 + d + 2098751))
  simp only [cleanupTop, l1, cl, asm, Nat.reduceSub]
  iterate 19 hstep
  exact Runs.nil _

theorem and7 {S : Nat} (h : S < 4) : (S &&& 7) % 4294967296 % 32 = S := by
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem busy_true {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P pile fk ph D F C S V : Nat)
    (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hS : S < 4)
    (hV : V < 64) (h : (M.get! (P + S + 24)).toNat = V) :
    Runs env cleanupBusy ⟨{ st with mem := M }, cl P pile fk ph D F C S V, []⟩
      (.normal, ⟨{ st with mem := M.set! (P + 34) (CleanupGuards.busyVal (M.get! (P + 34)) S) },
        cl P pile fk ph D F C S V, []⟩) := by
  simp only [cleanupBusy, cl, asm]
  iterate 6 hstep
  simp only [h, decide_true, if_true]
  refine Runs.if_then (c1 := ?c1) rfl (by decide) ?thn ?rest
  case thn =>
    iterate 10 hstep
    rw [and7 hS]
    exact Runs.nil _
  exact Runs.nil _

theorem busy_false {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P pile fk ph D F C S V : Nat)
    (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hS : S < 4)
    (hV : V < 64) (h : (M.get! (P + S + 24)).toNat ≠ V) :
    Runs env cleanupBusy ⟨{ st with mem := M }, cl P pile fk ph D F C S V, []⟩
      (.normal, ⟨{ st with mem := M }, cl P pile fk ph D F C S V, []⟩) := by
  simp only [cleanupBusy, cl, asm]
  iterate 6 hstep
  simp only [h, decide_false, Bool.false_eq_true, if_false]
  refine Runs.if_else (c1 := ?c1) rfl ?els ?rest
  case els => exact Runs.nil _
  exact Runs.nil _

theorem andBool (a b : Bool) :
    ((if a = true then 1 else 0 : BitVec 32) &&& if b = true then 1 else 0) =
      if (a && b) = true then 1 else 0 := by
  cases a <;> cases b <;> decide

/-- The memory after the lone-king branch. -/
def kingMem (M : ByteArray) (P S F ph : Nat) : ByteArray :=
  let M1 := ((M.set! (P + 33) (M.get! (P + 33) + UInt8.ofNat 1)).set! (P + 32)
    (M.get! (P + 32) + UInt8.ofNat F)).set! (P + S + 28) (M.get! (P + S + 28) - UInt8.ofNat F)
  writeLE M1 P 4 (BitVec.ofNat 32 (readLE M P 4) - BitVec.ofNat 32 ph).toNat

theorem king_true {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P pile fk ph D F C S V : Nat)
    (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hS : S < 4)
    (hF : F < 250) (hph : ph < 2 ^ 32) (hfk : fk < 65536) (hC' : C < 250) (hD : D = 1)
    (hC : C % 16 = 13) :
    Runs env cleanupKing ⟨{ st with mem := M }, cl P pile fk ph D F C S V, []⟩
      (.normal, ⟨{ st with mem := kingMem M P S F ph },
        cl P pile (fk &&& readLE M (S * 2 + 1336) 2) ph 0 1 C S V, []⟩) := by
  have hk := readLE_lt M (S * 2 + 1336) 2
  simp only [cleanupKing, cleanupKingBody, cl, asm]
  iterate 9 hstep
  simp only [hD, hC, decide_true, andBool, Bool.and_true, if_true]
  refine Runs.if_then (c1 := ?c1) rfl (by decide) ?thn ?rest
  case thn =>
    iterate 39 hstep
    exact Runs.nil _
  exact Runs.nil _

theorem king_false {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P pile fk ph D F C S V : Nat)
    (hs : M.size = 2162688) (hD : D ≤ 5) (hC' : C < 250) (h : ¬ (D = 1 ∧ C % 16 = 13)) :
    Runs env cleanupKing ⟨{ st with mem := M }, cl P pile fk ph D F C S V, []⟩
      (.normal, ⟨{ st with mem := M }, cl P pile fk ph D F C S V, []⟩) := by
  simp only [cleanupKing, cl, asm]
  iterate 9 hstep
  have : (decide (D = 1) && decide (C % 16 = 13)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [andBool, this, Bool.false_eq_true, if_false]
  refine Runs.if_else (c1 := ?c1) rfl ?els ?rest
  case els => exact Runs.nil _
  exact Runs.nil _

/-- The memory after the final depth and flute stores. -/
def postMem (M : ByteArray) (P pile D F : Nat) : ByteArray :=
  (M.set! (P + pile + 4) (UInt8.ofNat D)).set! (P + pile + 14) (UInt8.ofNat F)

theorem post_runs {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P pile fk ph D F C S V : Nat)
    (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hpile : pile < 10)
    (hD : D ≤ 5) (hF : F < 250) :
    Runs env cleanupPost ⟨{ st with mem := M }, cl P pile fk ph D F C S V, []⟩
      (.normal, ⟨{ st with mem := postMem M P pile D F }, cl P pile fk ph D F C S V,
        [.i32 (BitVec.ofNat 32 fk)]⟩) := by
  simp only [cleanupPost, cl, asm]
  iterate 11 hstep
  exact Runs.nil _

/-! ## Composition helpers -/

theorem PosAt.with_hash {M M' : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G)
    (hfr : ∀ a, P + 4 ≤ a ∨ a < P → M'.get! a = M.get! a) {v : UInt32}
    (hh : readLE M' P 4 = v.toNat) : PosAt M' P { G with hash := v } where
  hash := hh
  pileDepth i hi := by rw [u8_congr (hfr _ (by omega))]; exact h.pileDepth i hi
  pileFlute i hi := by rw [u8_congr (hfr _ (by omega))]; exact h.pileFlute i hi
  aces i hi := by rw [u8_congr (hfr _ (by omega))]; exact h.aces i hi
  kings i hi := by rw [u8_congr (hfr _ (by omega))]; exact h.kings i hi
  usedSpace := by rw [u8_congr (hfr _ (by omega))]; exact h.usedSpace
  freePiles := by rw [u8_congr (hfr _ (by omega))]; exact h.freePiles
  busyAces := by rw [u8_congr (hfr _ (by omega))]; exact h.busyAces

theorem PosAt.with_usedSpace {M M' : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G)
    (hfr : ∀ a, a ≠ P + 32 → M'.get! a = M.get! a) {v : UInt8} (hu : M'.get! (P + 32) = v) :
    PosAt M' P { G with usedSpace := v } where
  hash := by
    rw [show u32 M' P = u32 M P from readLE_congr fun j hj => hfr _ (by omega)]; exact h.hash
  pileDepth i hi := by rw [u8_congr (hfr _ (by omega))]; exact h.pileDepth i hi
  pileFlute i hi := by rw [u8_congr (hfr _ (by omega))]; exact h.pileFlute i hi
  aces i hi := by rw [u8_congr (hfr _ (by omega))]; exact h.aces i hi
  kings i hi := by rw [u8_congr (hfr _ (by omega))]; exact h.kings i hi
  usedSpace := by simp [u8, hu]
  freePiles := by rw [u8_congr (hfr _ (by omega))]; exact h.freePiles
  busyAces := by rw [u8_congr (hfr _ (by omega))]; exact h.busyAces

/-- `block [loop body]` whose loop is left by a branch to the block. -/
theorem block_loop {σ} {env : Env σ} {body is : List Instr} {s0 s1 : Store σ}
    {l0 l1 : List Val} {r}
    (h : RunsI env (.loop .empty body) ⟨s0, l0, []⟩ (.br 0, ⟨s1, l1, []⟩))
    (hr : Runs env is ⟨s1, l1, []⟩ r) :
    Runs env (.block .empty [.loop .empty body] :: is) ⟨s0, l0, []⟩ r :=
  Runs.block_head (np := 0) (nr := 0) (sig := .br 0) (c1 := ⟨s1, l1, []⟩) rfl
    (Runs.cons_abrupt h (by simp)) hr

/-! ## The module -/

theorem cleanupPile_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fCleanupPile - env.module.imports.length]? = some Code.cleanupPile.toFunc := by
  rw [hmod]; rfl

theorem cleanupPile_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.cleanupPile.toFunc.typeIdx]? = some ⟨[.i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem cleanupPile_locals :
    (Code.cleanupPile.toFunc.locals.map ValType.default) =
      [.i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0),
       .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0),
       .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0)] := rfl

theorem cleanupPile_body :
    Code.cleanupPile.toFunc.body =
      cleanupPre ++ (.local_get 4 :: .eqz .i32 :: .if_ .empty cleanupEmpty cleanupNonempty ::
        cleanupPost) := rfl

/-- The position after the lone-king branch and the final stores. -/
theorem king_pos {M : ByteArray} {P n s F : Nat} {G : PosType} (h : PosAt M P G) (hn : n < 10)
    (hs : s < 4) (PH : UInt32) (hsz : P + 36 ≤ M.size) :
    PosAt (postMem (kingMem M P s F PH.toNat) P n 0 1) P
      { G with
        freePiles := G.freePiles + 1
        usedSpace := G.usedSpace + UInt8.ofNat F
        kings := G.kings.set s (G.kings[s] - UInt8.ofNat F) hs
        hash := G.hash - PH
        pileDepth := G.pileDepth.set n 0 hn
        pileFlute := G.pileFlute.set n 1 hn } := by
  have hv : (BitVec.ofNat 32 G.hash.toNat - BitVec.ofNat 32 PH.toNat).toNat = (G.hash - PH).toNat := by
    rw [ofNat_toNat32, ofNat_toNat32, ← UInt32.toBitVec_sub]; rfl
  have k1 := PosAt.set_freePiles h (G.freePiles + 1) hsz
  have k2 := PosAt.set_usedSpace k1 (G.usedSpace + UInt8.ofNat F) (by simp; omega)
  have k3 := PosAt.set_kings k2 hs (G.kings[s] - UInt8.ofNat F) (by simp; omega)
  have k4 := PosAt.set_hash k3 (G.hash - PH) (by simp; omega)
  have k5 := PosAt.set_pileDepth k4 hn 0 (by simp; omega)
  have k6 := PosAt.set_pileFlute k5 hn 1 (by simp; omega)
  have hh : readLE M P 4 = G.hash.toNat := h.hash
  simp only [postMem, kingMem, show P + s + 28 = P + 28 + s by omega,
    show P + n + 4 = P + 4 + n by omega, show P + n + 14 = P + 14 + n by omega,
    h.get_freePiles, h.get_usedSpace, h.get_kings hs, hh, hv]
  exact k6

/-! ## The theorem -/

open CleanupGuards in
/-- **`cleanupPile` refines `Solver.cleanupPile`** for a non-empty pile.  The position lives
at `P` in the arena; the hypotheses are the bounds `cleanupPile_nonempty_eq` needs.  The Lean
function succeeds, the wasm call returns the same forced-kings word, the position in the new
memory holds the Lean result, and nothing outside the position changes. -/
theorem cleanup_nonempty {σ} (env : Env σ) (hmod : env.module = solverModule)
    (st : Store σ) (g : Globals) (game : PosType) (P : Nat) (pile : UInt32)
    (hg : LayoutAt st.mem g) (htab : TablesAt st.mem) (hpos : PosAt st.mem P game)
    (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes) (hpile : pile.toNat < 10)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (d B : UInt8) (hdd : game.pileDepth[pile.toNat]'hpile = d) (hd1 : 1 ≤ d.toNat)
    (hd5 : d.toNat ≤ 5) (hBB : (g.pos2card[pile.toNat]'hpile)[d.toNat - 1]'(by omega) = B)
    (hB1 : 1 ≤ B.toNat) (hB64 : B.toNat < 64) :
    ∃ fk game' mem', (Solver.cleanupPile pile).run (g, game) = .ok fk (g, game') ∧
      Calls env fCleanupPile [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat)] st
        ([.i32 (BitVec.ofNat 32 fk.toNat)], { st with mem := mem' }) ∧
      PosAt mem' P game' ∧ Outside P st.mem mem' := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 36 ≤ 2162688 := hPs
  have hs : st.mem.size = 2162688 := hg.size
  -- the Lean side
  have hidx : (d - 1).toUInt32.toNat < 5 := by
    show (d - 1).toNat < 5
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; exact hd1)]
    have : (1 : UInt8).toNat = 1 := rfl
    omega
  have hd1' : (d - 1).toUInt32.toNat = d.toNat - 1 := by
    show (d - 1).toNat = _
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; exact hd1)]; rfl
  have hBB' : (g.pos2card[pile.toNat]'hpile)[(d - 1).toUInt32.toNat]'hidx = B := by
    simp only [hd1']; exact hBB
  have hs16 : (SUIT B).toUInt32.toNat = B.toNat / 16 := SUIT_toNat B
  have hs4 : (SUIT B).toUInt32.toNat < 4 := by rw [hs16]; omega
  have hprev : (B - 1).toNat < 64 := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; exact hB1)]
    have : (1 : UInt8).toNat = 1 := rfl
    omega
  obtain ⟨m, f, hmg, hmx, hfg, hfx, hrun⟩ := cleanupPile_nonempty_eq pile g game B
    (pileHashes[pile.toNat]'hpile) hpile rfl (by rw [hdd]; omega) (by rw [hdd]; omega)
    (by simp only [hdd]; exact hidx) (by simp only [hdd]; exact hBB') hs4 hprev hpiles
  simp only [hdd] at hmg hmx hrun
  obtain ⟨hm, hgW, hxW⟩ := merge_guards hg hpile pile rfl _ game hd1 hd5 hB64 m hmg hmx
  obtain ⟨hfB, hGW, hfxW⟩ := freed_guards hg hpos hpiles hB1 hB64
    { game with hash := game.hash - UInt32.ofNat m * pileHashes[pile.toNat]'hpile }
    (1 + UInt8.ofNat m) rfl rfl f hfg hfx
  -- memory facts at entry
  have hph : readLE st.mem (pile.toNat * 4 + 1296) 4 = (pileHashes[pile.toNat]'hpile).toNat := by
    have := htab.pileHashes pile.toNat hpile
    simp only [u32, pileHashesAddr] at this
    rw [show pile.toNat * 4 + 1296 = 1296 + 4 * pile.toNat by omega, this]
  have hdep : (st.mem.get! (P + pile.toNat + 4)).toNat = d.toNat := by
    have := hpos.pileDepth pile.toNat hpile
    simp only [u8, readLE_one, hdd] at this
    rw [show P + pile.toNat + 4 = P + 4 + pile.toNat by omega]; exact this
  have hb : (st.mem.get! (pile.toNat * 5 + d.toNat + 2098751)).toNat = B.toNat := by
    have := hg.pos2card pile.toNat (d.toNat - 1) hpile (by omega)
    simp only [u8, readLE_one, pos2cardAddr, hBB] at this
    rw [← this]; congr 2; omega
  have hcp0 : ∀ x, x < 64 → (st.mem.get! (x + 2098624)).toNat < 10 := fun x hx => by
    have := hg.card2pile x hx
    simp only [u8, readLE_one, card2pileAddr] at this
    rw [show x + 2098624 = 2098624 + x by omega, this]; exact hpiles x hx
  -- the merge loop
  have hh0 : readLE st.mem P 4 = (game.hash - UInt32.ofNat 0 * pileHashes[pile.toNat]'hpile).toNat := by
    have := hpos.hash; simp only [u32] at this; rw [this]; congr 2; simp
  obtain ⟨M1, hM1s, hM1f, hM1h, hrunM⟩ := merge_loop env st st.mem game.hash
    (pileHashes[pile.toNat]'hpile) P pile.toNat 65535 d.toNat B.toNat (B.toNat / 16)
    (B.toNat - 1) m hs hP' hPs' hpile hd5 hB64 hm
    (fun i hi => by rw [show pile.toNat * 5 + (d.toNat - i) + 2098750 =
      d.toNat - i + (pile.toNat * 5 + 2098752) - 2 by omega]; exact hgW i hi)
    (fun h => by rw [show pile.toNat * 5 + (d.toNat - m) + 2098750 =
      d.toNat - m + (pile.toNat * 5 + 2098752) - 2 by omega]; exact hxW h)
    m 0 (by omega) (by omega) st.mem rfl (fun _ _ => rfl) hh0
  -- the freed loop
  have e1 : ∀ a, P + 4 ≤ a ∨ a < P → M1.get! a = st.mem.get! a := hM1f
  obtain ⟨M2, hM2s, hM2f, hM2u, hrunF⟩ := freed_loop env st M1 game.usedSpace P pile.toNat 65535
    (pileHashes[pile.toNat]'hpile).toNat (d.toNat - m) (1 + m) (B.toNat + m) (B.toNat / 16) B.toNat f
    (by rw [hM1s, hs]) hP' hPs' hpile (by omega) (by omega) (by omega) (by omega) hB1 hB64 hfB
    (UInt32.toNat_lt _) (by omega)
    (fun x hx => by rw [e1 _ (Or.inr (by omega))]; exact hcp0 x hx)
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hGW j hj
      have hc := hcp0 (B.toNat - 1 - j) (by omega)
      rw [e1 _ (Or.inl (by omega)), e1 (B.toNat - 1 - j + 2098624) (Or.inr (by omega)),
        e1 _ (Or.inl (by omega)), e1 (B.toNat - 1 - j + 2098688) (Or.inr (by omega)),
        show P + B.toNat / 16 + 24 = P + B.toNat / 16 + 24 from rfl]
      refine ⟨h1, ?_⟩
      rw [show P + (st.mem.get! (B.toNat - 1 - j + 2098624)).toNat + 4 =
        P + 4 + (st.mem.get! (B.toNat - 1 - j + 2098624)).toNat by omega]
      exact h2)
    (fun h => by
      apply hfxW
      have hc := hcp0 (B.toNat - 1 - f) (by omega)
      rw [e1 _ (Or.inl (by omega)), e1 (B.toNat - 1 - f + 2098624) (Or.inr (by omega)),
        e1 _ (Or.inl (by omega)), e1 (B.toNat - 1 - f + 2098688) (Or.inr (by omega))] at h
      rw [show P + 4 + (st.mem.get! (B.toNat - 1 - f + 2098624)).toNat =
        P + (st.mem.get! (B.toNat - 1 - f + 2098624)).toNat + 4 by omega]
      exact h)
    f 0 (by omega) (by omega) M1 rfl (fun _ _ => rfl)
    (by rw [e1 _ (Or.inl (by omega)), hpos.get_usedSpace]; simp)
  simp only [Nat.sub_zero, Nat.add_zero] at hrunM hrunF
  -- the position after the two loops
  have hpos2 : PosAt M2 P { game with
      hash := game.hash - UInt32.ofNat m * pileHashes[pile.toNat]'hpile,
      usedSpace := game.usedSpace - UInt8.ofNat f } :=
    PosAt.with_usedSpace (PosAt.with_hash hpos hM1f hM1h) hM2f hM2u
  have hM2s' : M2.size = 2162688 := by rw [hM2s, hM1s, hs]
  have hM2o : ∀ a, P + 4 ≤ a ∨ a < P → a ≠ P + 32 → M2.get! a = st.mem.get! a :=
    fun a h1 h2 => by rw [hM2f a h2, e1 a h1]
  -- the busy test
  have hprevN : (B - 1 - UInt8.ofNat f).toNat = B.toNat - 1 - f := by
    have h1 : (B - 1).toNat = B.toNat - 1 := by have := u8_sub_ofNat B (i := 1) hB1; simpa using this
    rw [u8_sub_ofNat _ (by omega), h1]
  have hacesM : (M2.get! (P + B.toNat / 16 + 24)) = game.aces[(SUIT B).toUInt32.toNat]'hs4 := by
    rw [hM2o _ (Or.inl (by omega)) (by omega), show P + B.toNat / 16 + 24 = P + 24 + B.toNat / 16 by omega]
    simp only [hs16]; exact hpos.get_aces (by omega)
  have hbusyIff : ((game.aces[(SUIT B).toUInt32.toNat]'hs4 == B - 1 - UInt8.ofNat f) = true) ↔
      (M2.get! (P + B.toNat / 16 + 24)).toNat = B.toNat - 1 - f := by
    rw [hacesM, beq_iff_eq, ← UInt8.toNat_inj, hprevN]
  have hbusyVal : busyVal (M2.get! (P + 34)) (B.toNat / 16) =
      game.busyAces ||| (1 : UInt8) <<< SUIT B := by
    have hsu : SUIT B = UInt8.ofNat (B.toNat / 16) := by
      apply UInt8.toNat_inj.1; rw [SUIT_toNat, UInt8.toNat_ofNat']; omega
    rw [hM2o _ (Or.inl (by omega)) (by omega), hpos.get_busyAces, hsu]
    have := busyVal_all game.busyAces.toNat game.busyAces.toNat_lt (B.toNat / 16) (by omega)
    rwa [UInt8.ofNat_toNat] at this
  obtain ⟨M3, hrunB, hpos3, hM3s, hM3f⟩ : ∃ M3, Runs env cleanupBusy
      ⟨{ st with mem := M2 }, cl P pile.toNat 65535 (pileHashes[pile.toNat]'hpile).toNat
        (d.toNat - m) (1 + m + f) (B.toNat + m) (B.toNat / 16) (B.toNat - 1 - f), []⟩
      (.normal, ⟨{ st with mem := M3 }, cl P pile.toNat 65535 (pileHashes[pile.toNat]'hpile).toNat
        (d.toNat - m) (1 + m + f) (B.toNat + m) (B.toNat / 16) (B.toNat - 1 - f), []⟩) ∧
      PosAt M3 P (if game.aces[(SUIT B).toUInt32.toNat]'hs4 == B - 1 - UInt8.ofNat f then
          { game with
            hash := game.hash - UInt32.ofNat m * pileHashes[pile.toNat]'hpile,
            usedSpace := game.usedSpace - UInt8.ofNat f,
            busyAces := game.busyAces ||| (1 : UInt8) <<< SUIT B }
        else { game with
            hash := game.hash - UInt32.ofNat m * pileHashes[pile.toNat]'hpile,
            usedSpace := game.usedSpace - UInt8.ofNat f }) ∧
      M3.size = M2.size ∧ ∀ a, a ≠ P + 34 → M3.get! a = M2.get! a := by
    by_cases hbL : (game.aces[(SUIT B).toUInt32.toNat]'hs4 == B - 1 - UInt8.ofNat f) = true
    · refine ⟨_, busy_true env st M2 P pile.toNat 65535 _ _ _ _ _ _ hM2s' hP' hPs' (by omega)
        (by omega) (hbusyIff.1 hbL), ?_, by simp, fun a ha => ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha)⟩
      simp only [hbL, if_true]
      rw [hbusyVal]
      exact PosAt.set_busyAces hpos2 _ (by omega)
    · refine ⟨_, busy_false env st M2 P pile.toNat 65535 _ _ _ _ _ _ hM2s' hP' hPs' (by omega)
        (by omega) (fun h => hbL (hbusyIff.2 h)), ?_, rfl, fun _ _ => rfl⟩
      simp only [hbL, Bool.false_eq_true, if_false]
      exact hpos2
  have hM3s' : M3.size = 2162688 := by rw [hM3s, hM2s']
  have hO3 : Outside P st.mem M3 := ⟨by rw [hM3s', hs], fun a ha => by
    rw [hM3f a (by omega), hM2o a (by omega) (by omega)]⟩
  -- the run up to the lone-king check, as a function of what follows
  have hrunNE : ∀ (M4 : ByteArray) (L4 : List Val),
      Runs env cleanupKing ⟨{ st with mem := M3 }, cl P pile.toNat 65535
        (pileHashes[pile.toNat]'hpile).toNat (d.toNat - m) (1 + m + f) (B.toNat + m) (B.toNat / 16)
        (B.toNat - 1 - f), []⟩ (.normal, ⟨{ st with mem := M4 }, L4, []⟩) →
      Runs env cleanupNonempty ⟨{ st with mem := st.mem },
        l1 P pile.toNat (readLE st.mem (pile.toNat * 4 + 1296) 4)
          (st.mem.get! (P + pile.toNat + 4)).toNat, []⟩ (.normal, ⟨{ st with mem := M4 }, L4, []⟩) := by
    intro M4 L4 hK
    have hT := top_runs env st st.mem P pile.toNat (readLE st.mem (pile.toNat * 4 + 1296) 4)
      (st.mem.get! (P + pile.toNat + 4)).toNat hs hpile (by omega) (by omega)
      (by rw [hph]; exact UInt32.toNat_lt _) (by rw [hdep, hb]; exact hB1)
    rw [hdep, hb, hph] at hT
    rw [hph, hdep]
    simp only [cleanupNonempty, asm, List.append_assoc, List.cons_append, List.nil_append]
    refine Runs.append hT ?_
    refine block_loop hrunM ?_
    refine block_loop hrunF ?_
    exact Runs.append hrunB hK
  have hdv : UInt8.ofNat (d.toNat - m) = d - UInt8.ofNat m := by
    apply UInt8.toNat_inj.1; rw [UInt8.toNat_ofNat', u8_sub_ofNat d (by omega)]; omega
  have hfv : UInt8.ofNat (1 + m + f) = 1 + UInt8.ofNat m + UInt8.ofNat f := by
    apply UInt8.toNat_inj.1
    have h1 : (1 : UInt8).toNat = 1 := rfl
    rw [UInt8.toNat_ofNat', u8_add_ofNat _ (by rw [u8_add_ofNat _ (by rw [h1]; omega), h1]; omega),
      u8_add_ofNat _ (by rw [h1]; omega), h1]
    omega
  -- the whole body, given the run of the non-empty branch
  have hbody : ∀ (M4 : ByteArray) (L4 : List Val), Runs env cleanupNonempty
        ⟨{ st with mem := st.mem }, l1 P pile.toNat (readLE st.mem (pile.toNat * 4 + 1296) 4)
          (st.mem.get! (P + pile.toNat + 4)).toNat, []⟩ (.normal, ⟨{ st with mem := M4 }, L4, []⟩) →
      ∀ r, Runs env cleanupPost ⟨{ st with mem := M4 }, L4, []⟩ r →
      Runs env Code.cleanupPile.toFunc.body
        ⟨st, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat)] ++
          Code.cleanupPile.toFunc.locals.map ValType.default, []⟩ r := by
    intro M4 L4 hNE r hPost
    rw [cleanupPile_body, cleanupPile_locals]
    refine Runs.append (pre_runs env st P pile.toNat hs hP' hPs' hpile) ?_
    simp only [l1]
    iterate 2 hstep
    have hz : (BitVec.ofNat 32 d.toNat == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
    simp only [hdep, hz, Bool.false_eq_true, if_false]
    refine Runs.if_head_else (np := 0) (nr := 0) (sig := .normal) (c1 := ⟨{ st with mem := M4 }, L4, []⟩)
      (s := []) rfl rfl ?_ ?_
    · simpa [l1, hdep] using hNE
    · simpa [afterBlock] using hPost
  have hph' : (pileHashes[pile.toNat]'hpile).toNat < 2 ^ 32 := UInt32.toNat_lt _
  have hcall : ∀ (M5 : ByteArray) (fk : Nat) (L5 : List Val), Runs env Code.cleanupPile.toFunc.body
        ⟨st, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat)] ++
          Code.cleanupPile.toFunc.locals.map ValType.default, []⟩
        (.normal, ⟨{ st with mem := M5 }, L5, [.i32 (BitVec.ofNat 32 fk)]⟩) →
      Calls env fCleanupPile [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat)] st
        ([.i32 (BitVec.ofNat 32 fk)], { st with mem := M5 }) := fun M5 fk L5 h =>
    Calls.func (by rw [hmod]; decide) (cleanupPile_func hmod) (cleanupPile_type hmod) h
  by_cases hking : d.toNat - m = 1 ∧ (B.toNat + m) % 16 = 13
  · -- the lone king leaves the pile
    obtain ⟨hk1, hk2⟩ := hking
    have hkL : (d - UInt8.ofNat m == 1 && VALUE (B + UInt8.ofNat m) == 13) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ← UInt8.toNat_inj, ← UInt8.toNat_inj,
        u8_sub_ofNat d (by omega), VALUE_toNat, u8_add_ofNat _ (by omega)]
      exact ⟨hk1, hk2⟩
    simp only [cleanupRunResult, hkL, if_true] at hrun
    have hK := king_true env st M3 P pile.toNat 65535 (pileHashes[pile.toNat]'hpile).toNat
      (d.toNat - m) (1 + m + f) (B.toNat + m) (B.toNat / 16) (B.toNat - 1 - f) hM3s' hP' hPs'
      (by omega) (by omega) hph' (by omega) (by omega) hk1 hk2
    have hPo := post_runs env st (kingMem M3 P (B.toNat / 16) (1 + m + f)
      (pileHashes[pile.toNat]'hpile).toNat) P pile.toNat
      (65535 &&& readLE M3 (B.toNat / 16 * 2 + 1336) 2) (pileHashes[pile.toNat]'hpile).toNat 0 1
      (B.toNat + m) (B.toNat / 16) (B.toNat - 1 - f) (by simp [kingMem, hM3s']) hP' hPs' hpile
      (by omega) (by omega)
    have hkm : 65535 &&& readLE M3 (B.toNat / 16 * 2 + 1336) 2 =
        (0xffff &&& kingOnPileMap[(SUIT B).toUInt32.toNat]'hs4).toNat := by
      rw [readLE_congr (m' := st.mem) (fun k hk => hO3.2 _ (by omega))]
      have := htab.kingOnPileMap (B.toNat / 16) (by omega)
      simp only [u16, kingOnPileMapAddr] at this
      rw [show B.toNat / 16 * 2 + 1336 = 1336 + 2 * (B.toNat / 16) by omega, this,
        UInt16.toNat_and]
      simp only [hs16]; rfl
    refine ⟨_, _, postMem (kingMem M3 P (B.toNat / 16) (1 + m + f)
      (pileHashes[pile.toNat]'hpile).toNat) P pile.toNat 0 1, hrun, ?_, ?_, ?_⟩
    · rw [← hkm]; exact hcall _ _ _ (hbody _ _ (hrunNE _ _ hK) _ hPo)
    · rw [← hs16]
      have k := king_pos hpos3 hpile hs4 (F := 1 + m + f) (pileHashes[pile.toNat]'hpile)
        (by omega)
      rw [hfv] at k
      exact k
    · simp only [postMem, kingMem]
      exact (((((hO3.set _ ⟨by omega, by omega⟩).set _ ⟨by omega, by omega⟩).set _
        ⟨by omega, by omega⟩).write ⟨by omega, by omega⟩).set _ ⟨by omega, by omega⟩).set _
        ⟨by omega, by omega⟩
  · -- no lone king
    have hkL : (d - UInt8.ofNat m == 1 && VALUE (B + UInt8.ofNat m) == 13) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hk1 : d.toNat - m = 1
      · right
        rw [beq_eq_false_iff_ne]; intro h; apply hking; refine ⟨hk1, ?_⟩
        have := congrArg UInt8.toNat h
        rw [VALUE_toNat, u8_add_ofNat _ (by omega)] at this
        simpa using this
      · left
        rw [beq_eq_false_iff_ne]; intro h; apply hk1
        have := congrArg UInt8.toNat h; rw [u8_sub_ofNat d (by omega)] at this; simpa using this
    simp only [cleanupRunResult, hkL, Bool.false_eq_true, if_false] at hrun
    have hK := king_false env st M3 P pile.toNat 65535 (pileHashes[pile.toNat]'hpile).toNat
      (d.toNat - m) (1 + m + f) (B.toNat + m) (B.toNat / 16) (B.toNat - 1 - f) hM3s' (by omega)
      (by omega) hking
    have hPo := post_runs env st M3 P pile.toNat 65535 (pileHashes[pile.toNat]'hpile).toNat
      (d.toNat - m) (1 + m + f) (B.toNat + m) (B.toNat / 16) (B.toNat - 1 - f) hM3s' hP' hPs' hpile
      (by omega) (by omega)
    refine ⟨_, _, _, hrun, hcall _ _ _ (hbody _ _ (hrunNE _ _ hK) _ hPo), ?_, ?_⟩
    · have h1 := PosAt.set_pileDepth hpos3 hpile (UInt8.ofNat (d.toNat - m)) (by omega)
      have h2 := PosAt.set_pileFlute h1 hpile (UInt8.ofNat (1 + m + f)) (by simp; omega)
      rw [hdv, hfv] at h2
      simp only [postMem, show P + pile.toNat + 4 = P + 4 + pile.toNat by omega,
        show P + pile.toNat + 14 = P + 14 + pile.toNat by omega, hdv, hfv]
      exact h2
    · exact (hO3.set _ ⟨by omega, by omega⟩).set _ ⟨by omega, by omega⟩

/-- **`cleanupPile` refines `Solver.cleanupPile`** for an empty pile: `freePiles` goes up,
depth 0 and flute 1 are written back. -/
theorem cleanup_empty {σ} (env : Env σ) (hmod : env.module = solverModule)
    (st : Store σ) (g : Globals) (game : PosType) (P : Nat) (pile : UInt32)
    (hs : st.mem.size = memBytes) (hpos : PosAt st.mem P game)
    (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes) (hpile : pile.toNat < 10)
    (hd0 : game.pileDepth[pile.toNat]'hpile = 0) :
    ∃ fk game' mem', (Solver.cleanupPile pile).run (g, game) = .ok fk (g, game') ∧
      Calls env fCleanupPile [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat)] st
        ([.i32 (BitVec.ofNat 32 fk.toNat)], { st with mem := mem' }) ∧
      PosAt mem' P game' ∧ Outside P st.mem mem' := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 36 ≤ 2162688 := hPs
  have hs' : st.mem.size = 2162688 := hs
  have hrun := cleanupPile_empty_eq pile g game hpile hd0
  have hdep : (st.mem.get! (P + pile.toNat + 4)).toNat = 0 := by
    rw [show P + pile.toNat + 4 = P + 4 + pile.toNat by omega, hpos.get_pileDepth hpile, hd0]; rfl
  let M1 := st.mem.set! (P + 33) (st.mem.get! (P + 33) + UInt8.ofNat 1)
  let M2 := (M1.set! (P + pile.toNat + 4) (UInt8.ofNat 0)).set! (P + pile.toNat + 14)
    (UInt8.ofNat 1)
  have hM1 : M1.size = 2162688 := by simp [M1, hs']
  have hbody : Runs env Code.cleanupPile.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat)] ++
        Code.cleanupPile.toFunc.locals.map ValType.default, []⟩
      (.normal, ⟨{ st with mem := M2 }, l1 P pile.toNat (readLE st.mem (pile.toNat * 4 + 1296) 4) 0,
        [.i32 (BitVec.ofNat 32 65535)]⟩) := by
    rw [cleanupPile_body, cleanupPile_locals]
    refine Runs.append (pre_runs env st P pile.toNat hs' hP' hPs' hpile) ?_
    simp only [l1]
    iterate 2 hstep
    simp only [hdep, show (BitVec.ofNat 32 0 == 0) = true from rfl, if_true]
    refine Runs.if_head_then (np := 0) (nr := 0) (sig := .normal) (s := [])
      (c1 := ⟨{ st with mem := M1 }, l1 P pile.toNat (readLE st.mem (pile.toNat * 4 + 1296) 4) 0, []⟩)
      rfl rfl (by decide) ?_ ?_
    · simp only [cleanupEmpty, asm]
      iterate 6 hstep
      exact Runs.nil _
    · simp only [afterBlock, cleanupPost, asm, List.append_nil, l1]
      iterate 11 hstep
      exact Runs.nil _
  refine ⟨_, _, M2, hrun, Calls.func (by rw [hmod]; decide) (cleanupPile_func hmod)
    (cleanupPile_type hmod) hbody, ?_, ?_⟩
  · have k1 := PosAt.set_freePiles hpos (game.freePiles + 1) (by omega)
    have k2 := PosAt.set_pileDepth k1 hpile 0 (by simp; omega)
    have k3 := PosAt.set_pileFlute k2 hpile 1 (by simp; omega)
    simp only [M2, M1, show P + pile.toNat + 4 = P + 4 + pile.toNat by omega,
      show P + pile.toNat + 14 = P + 14 + pile.toNat by omega, hpos.get_freePiles]
    exact k3
  · exact ((Outside.refl P st.mem |>.set _ ⟨by omega, by omega⟩).set _ ⟨by omega, by omega⟩).set _
      ⟨by omega, by omega⟩

/-- Every `pos2card` entry is a real card. -/
def RealCards (g : Globals) : Prop :=
  ∀ p d (hp : p < 10) (hd : d < 5), 1 ≤ (g.pos2card[p][d]).toNat ∧ (g.pos2card[p][d]).toNat < 64

/-- Every `card2pile` entry is a pile index. -/
def PileIdx (g : Globals) : Prop := ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10

/-- **`cleanupPile` refines `Solver.cleanupPile`**, empty pile or not. -/
theorem cleanup_sim {σ} (env : Env σ) (hmod : env.module = solverModule)
    (st : Store σ) (g : Globals) (game : PosType) (P : Nat) (pile : UInt32)
    (hg : LayoutAt st.mem g) (htab : TablesAt st.mem) (hpos : PosAt st.mem P game)
    (hreal : RealCards g) (hpiles : PileIdx g)
    (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes) (hpile : pile.toNat < 10)
    (hd5 : (game.pileDepth[pile.toNat]'hpile).toNat ≤ 5) :
    ∃ fk game' mem', (Solver.cleanupPile pile).run (g, game) = .ok fk (g, game') ∧
      Calls env fCleanupPile [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat)] st
        ([.i32 (BitVec.ofNat 32 fk.toNat)], { st with mem := mem' }) ∧
      PosAt mem' P game' ∧ Outside P st.mem mem' := by
  by_cases hd0 : game.pileDepth[pile.toNat]'hpile = 0
  · exact cleanup_empty env hmod st g game P pile hg.size hpos hP hPs hpile hd0
  · have hd1 : 1 ≤ (game.pileDepth[pile.toNat]'hpile).toNat := by
      rcases Nat.eq_zero_or_pos (game.pileDepth[pile.toNat]'hpile).toNat with h | h
      · exact absurd (UInt8.toNat_inj.1 (by rw [h]; rfl)) hd0
      · exact h
    obtain ⟨h1, h2⟩ := hreal pile.toNat ((game.pileDepth[pile.toNat]'hpile).toNat - 1) hpile
      (by omega)
    exact cleanup_nonempty env hmod st g game P pile hg htab hpos hP hPs hpile hpiles _ _ rfl hd1
      hd5 rfl h1 h2

end Seahaven.Webassembly.CleanupPileSim
