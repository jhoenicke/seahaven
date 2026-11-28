import Seahaven.MathlibImports
import Wasm.Step
import Seahaven.Wasm.SuitCode

/-!
# The suit loop of function 8

Per suit, the wasm scans the cards from the ace up (twelve unrolled checks
`aceChunk`, then the king) for the first one that is not free, stores the ace,
then walks down from the king.  Here: the scan, against the wasm-level freeness
`wfree` of a card; `SolveSim` relates `wfree` to `ConvertPre.freeAt`.
-/

namespace Wasm.SuitSim

open Wasm SolverCode8

set_option linter.unusedSimpArgs false

/-- Card `c` is free in the memory `M` whose pile depths start at `P4`: its
original depth is at least the current depth of its pile. -/
def wfree (M : ByteArray) (P4 c : Nat) : Prop :=
  (M.get! (P4 + (M.get! (c + 2098624)).toNat)).toNat ≤ (M.get! (c + 2098688)).toNat

instance (M : ByteArray) (P4 c : Nat) : Decidable (wfree M P4 c) := by
  unfold wfree; infer_instance

theorem or_small {a v : Nat} (hv : v < 16) : a * 16 ||| v = a * 16 + v := by
  rw [show a * 16 = a <<< 4 by simp [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hv)]

/-- One unrolled check. -/
theorem chunk_free {σ} (env : Env σ) (st : Store σ) (ls : List Val) (s P4 v : Nat)
    (hs : s < 4) (hv1 : 1 ≤ v) (hv : v ≤ 12) (hP4 : P4 + 16 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hglob : 2098752 ≤ st.mem.size)
    (hcp : (st.mem.get! (s * 16 + v + 2098624)).toNat < 16)
    (hl1 : ls[1]? = some (.i32 (BitVec.ofNat 32 (s * 16))))
    (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 P4))) (hlen : 4 < ls.length)
    (hfree : wfree st.mem P4 (s * 16 + v)) (rest : List Instr) (r : Signal × Cfg σ)
    (hr : Runs env rest ⟨st, ls, []⟩ r) : Runs env (aceChunk v ++ rest) ⟨st, ls, []⟩ r := by
  unfold wfree at hfree
  simp only [aceChunk, List.cons_append, List.nil_append]
  wstep [hl1]
  wstep
  wstep
  wstep
  rw [show s * 16 + (2098688 + v) = s * 16 + v + 2098688 by omega]
  wstep [hl4]
  wstep [hl1]
  wstep
  wstep
  wstep
  rw [show s * 16 + (2098624 + v) = s * 16 + v + 2098624 by omega]
  wstep
  wstep
  wstep
  simp only [Nat.not_lt.2 hfree, decide_false, Bool.false_eq_true, if_false]
  apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
  simpa [afterBlock] using hr

theorem chunk_nonfree {σ} (env : Env σ) (st : Store σ) (ls : List Val) (s P4 v : Nat)
    (hs : s < 4) (hv1 : 1 ≤ v) (hv : v ≤ 12) (hP4 : P4 + 16 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hglob : 2098752 ≤ st.mem.size)
    (hcp : (st.mem.get! (s * 16 + v + 2098624)).toNat < 16)
    (hl1 : ls[1]? = some (.i32 (BitVec.ofNat 32 (s * 16))))
    (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 P4))) (hlen : 4 < ls.length)
    (hnf : ¬ wfree st.mem P4 (s * 16 + v)) (rest : List Instr) :
    Runs env (aceChunk v ++ rest) ⟨st, ls, []⟩
      (.br 0, ⟨st, ls.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + v))), []⟩) := by
  unfold wfree at hnf
  simp only [aceChunk, List.cons_append, List.nil_append]
  wstep [hl1]
  wstep
  wstep
  wstep
  rw [show s * 16 + (2098688 + v) = s * 16 + v + 2098688 by omega]
  wstep [hl4]
  wstep [hl1]
  wstep
  wstep
  wstep
  rw [show s * 16 + (2098624 + v) = s * 16 + v + 2098624 by omega]
  wstep
  wstep
  wstep
  simp only [Nat.lt_of_not_le hnf, decide_true, if_true]
  apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl (by decide)
  · wstep [hl1]
    wstep
    wstep
    rw [or_small (by omega)]
    have hlen3 : 3 < ls.length := by omega
    wstep [hlen3]
    exact Runs.br_head _
  · rfl

/-- The twelve checks: they stop at the first card (value `a + 1`) that is not
free, or fall through when the ace to the queen are all free. -/
theorem chunks_run {σ} (env : Env σ) (st : Store σ) (ls : List Val) (s P4 a : Nat)
    (hs : s < 4) (hP4 : P4 + 16 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hglob : 2098752 ≤ st.mem.size)
    (hcp : ∀ v, 1 ≤ v → v ≤ 12 → (st.mem.get! (s * 16 + v + 2098624)).toNat < 16)
    (hl1 : ls[1]? = some (.i32 (BitVec.ofNat 32 (s * 16))))
    (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 P4))) (hlen : 4 < ls.length)
    (hfree : ∀ v, 1 ≤ v → v ≤ a → wfree st.mem P4 (s * 16 + v))
    (hstop : a < 12 → ¬ wfree st.mem P4 (s * 16 + (a + 1))) (rest : List Instr) :
    ∀ n k, k + n = 13 → 1 ≤ k → k ≤ a + 1 →
      (12 ≤ a → ∀ r, Runs env rest ⟨st, ls, []⟩ r →
        Runs env ((List.range' k n).flatMap aceChunk ++ rest) ⟨st, ls, []⟩ r) ∧
      (a < 12 → Runs env ((List.range' k n).flatMap aceChunk ++ rest) ⟨st, ls, []⟩
        (.br 0, ⟨st, ls.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + (a + 1)))), []⟩)) := by
  intro n
  induction n with
  | zero => intro k hk _ hka; refine ⟨fun _ r hr => by simpa using hr, fun ha => by omega⟩
  | succ n ih =>
    intro k hk hk1 hka
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
    by_cases hkv : k ≤ a
    · obtain ⟨h1, h2⟩ := ih (k + 1) (by omega) (by omega) (by omega)
      refine ⟨fun ha r hr => ?_, fun ha => ?_⟩
      · exact chunk_free env st ls s P4 k hs hk1 (by omega) hP4 hsz hglob (hcp k hk1 (by omega)) hl1
          hl4 hlen (hfree k hk1 hkv) _ r (h1 ha r hr)
      · exact chunk_free env st ls s P4 k hs hk1 (by omega) hP4 hsz hglob (hcp k hk1 (by omega)) hl1
          hl4 hlen (hfree k hk1 hkv) _ _ (h2 ha)
    · have hk' : k = a + 1 := by omega
      subst hk'
      refine ⟨fun ha => by omega, fun ha => ?_⟩
      exact chunk_nonfree env st ls s P4 (a + 1) hs hk1 (by omega) hP4 hsz hglob
        (hcp _ hk1 (by omega)) hl1 hl4 hlen (hstop ha) _

/-- The king-frontier walk: from the king down, while the card is free.  It
stops at value `13 - kr`, the first card from the top that is not free. -/
theorem kingloop_run {σ} (env : Env σ) (st : Store σ) (s P4 kr : Nat)
    (hs : s < 4) (hP4 : P4 + 16 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hglob : 2098752 ≤ st.mem.size) (hkr : kr ≤ 12)
    (hcp : ∀ v, 1 ≤ v → v ≤ 13 → (st.mem.get! (s * 16 + v + 2098624)).toNat < 16)
    (hkfree : ∀ t, t < kr → wfree st.mem P4 (s * 16 + (13 - t)))
    (hkstop : ¬ wfree st.mem P4 (s * 16 + (13 - kr))) :
    ∀ n t (ls : List Val), kr - t = n → t ≤ kr →
      ls[4]? = some (.i32 (BitVec.ofNat 32 P4)) → 8 < ls.length →
      ls[8]? = some (.i32 (BitVec.ofNat 32 (s * 16 + (13 - t)))) →
      RunsI env (.loop .empty kingLoop) ⟨st, ls, []⟩
        (.normal, ⟨st, (ls.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + (13 - kr))))).set 8
          (.i32 (BitVec.ofNat 32 (s * 16 + (13 - kr) - 1))), []⟩) := by
  intro n
  induction n with
  | zero =>
    intro t ls hn ht hl4 hlen hl8
    obtain rfl : t = kr := by omega
    unfold wfree at hkstop
    have hcpk := hcp (13 - t) (by omega) (by omega)
    have hlen3 : 3 < ls.length := by omega
    have hl4' : (ls.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + (13 - t)))))[4]? =
        some (.i32 (BitVec.ofNat 32 P4)) := by rw [List.getElem?_set_ne (by omega)]; exact hl4
    have hl3' : (ls.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + (13 - t)))))[3]? =
        some (.i32 (BitVec.ofNat 32 (s * 16 + (13 - t)))) := by
      rw [List.getElem?_set_self (by omega)]
    refine RunsI.of_eq (RunsI.loop_exit (c1 := ?kc1) (np := 0) (nr := 0) (by rfl) ?body) ?eq
    case body =>
      simp only [kingLoop]
      wstep [hl8]
      wstep [hlen3]
      iterate 15 wstep [List.getElem?_set_ne, List.getElem?_set_self, List.length_set, hl4, hlen]
      have hcpk := hcp (13 - t) (by omega) (by omega)
      simp only [show ¬ (st.mem.get! (P4 + (st.mem.get! (s * 16 + (13 - t) + 2098624)).toNat)).toNat ≤
        (st.mem.get! (s * 16 + (13 - t) + 2098688)).toNat from hkstop, decide_false,
        Bool.false_eq_true, if_false]
      refine Runs.br_if_not (s := []) ?h0 ?nl
      case h0 => rfl
      case nl => exact Runs.nil _
    case eq => rfl
  | succ n ih =>
    intro t ls hn ht hl4 hlen hl8
    have hfr := hkfree t (by omega)
    unfold wfree at hfr
    have hcpk := hcp (13 - t) (by omega) (by omega)
    have hlen3 : 3 < ls.length := by omega
    set ls' := (ls.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + (13 - t))))).set 8
      (.i32 (BitVec.ofNat 32 (s * 16 + (13 - t) - 1))) with hls'
    have hbody : Runs env kingLoop ⟨st, ls, []⟩ (.br 0, ⟨st, ls', []⟩) := by
      simp only [kingLoop]
      wstep [hl8]
      wstep [hlen3]
      iterate 15 wstep [List.getElem?_set_ne, List.getElem?_set_self, List.length_set, hl4, hlen]
      simp only [hfr, decide_true, if_true]
      refine Runs.br_if_taken (v := 1) (s := []) ?_ (by decide)
      rfl
    have hl4' : ls'[4]? = some (.i32 (BitVec.ofNat 32 P4)) := by
      rw [hls', List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hl4
    have hl8' : ls'[8]? = some (.i32 (BitVec.ofNat 32 (s * 16 + (13 - (t + 1))))) := by
      rw [hls', List.getElem?_set_self (by simp; omega)]
      congr 3; omega
    have hr := ih (t + 1) ls' (by omega) (by omega) hl4' (by rw [hls']; simp; omega) hl8'
    have hcollapse : (ls'.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + (13 - kr))))).set 8
        (.i32 (BitVec.ofNat 32 (s * 16 + (13 - kr) - 1))) =
        (ls.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + (13 - kr))))).set 8
        (.i32 (BitVec.ofNat 32 (s * 16 + (13 - kr) - 1))) := by
      rw [hls', List.set_comm _ _ (by omega : 8 ≠ 3), List.set_set, List.set_set]
    rw [hcollapse] at hr
    exact RunsI.loop_again (np := 0) (nr := 0) (by rfl) hbody hr

end Wasm.SuitSim
