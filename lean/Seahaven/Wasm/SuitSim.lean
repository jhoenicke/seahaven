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

theorem wfree_set {M : ByteArray} {P4 c a : Nat} {x : UInt8}
    (h1 : a ≠ c + 2098624) (h2 : a ≠ c + 2098688) (h3 : P4 + 16 ≤ a)
    (hcp : (M.get! (c + 2098624)).toNat < 16) :
    wfree (M.set! a x) P4 c ↔ wfree M P4 c := by
  unfold wfree
  rw [ByteArray.get!_set!_ne _ _ _ _ h1, ByteArray.get!_set!_ne _ _ _ _ h2,
    ByteArray.get!_set!_ne _ _ _ _ (by omega)]

/-- One iteration of the suit loop, for suit `s`: the ace run `a` (cards
`1 … a` free, `a + 1` not, unless `a = 13`) and the king run `kr` (cards
`13, 12, …` free, `13 - kr` not). -/
theorem suit_iter {σ} (env : Env σ) (st : Store σ) (ls : List Val) (s F a kr : Nat)
    (hs : s < 4) (ha : a ≤ 13) (hF : 2098812 ≤ F) (hFs : F + 48 ≤ st.mem.size)
    (hsz : st.mem.size < 2 ^ 32)
    (hcp : ∀ v, 1 ≤ v → v ≤ 13 → (st.mem.get! (s * 16 + v + 2098624)).toNat < 16)
    (hfree : ∀ v, 1 ≤ v → v ≤ a → wfree st.mem (F + 16) (s * 16 + v))
    (hstop : a < 13 → ¬ wfree st.mem (F + 16) (s * 16 + (a + 1)))
    (hkr : a < 13 → kr ≤ 12 - a)
    (hkfree : a < 13 → ∀ t, t < kr → wfree st.mem (F + 16) (s * 16 + (13 - t)))
    (hkstop : a < 13 → ¬ wfree st.mem (F + 16) (s * 16 + (13 - kr)))
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 (F + 16))))
    (hl5 : ls[5]? = some (.i32 (BitVec.ofNat 32 s)))
    (hl7 : ls[7]? = some (.i32 (BitVec.ofNat 32 (s * 16 + 14))))
    (hl13 : ls[13]? = some (.i32 (BitVec.ofNat 32 (F + 36))))
    (hl15 : ls[15]? = some (.i32 (BitVec.ofNat 32 (F + 40)))) (hlen : 15 < ls.length) :
    ∃ ls', ls'.length = ls.length ∧
      (∀ i, i ≠ 1 → i ≠ 3 → i ≠ 5 → i ≠ 7 → i ≠ 8 → ls'[i]? = ls[i]?) ∧
      ls'[5]? = some (.i32 (BitVec.ofNat 32 (s + 1))) ∧
      ls'[7]? = some (.i32 (BitVec.ofNat 32 ((s + 1) * 16 + 14))) ∧
      Runs env f8suit ⟨st, ls, []⟩
        (if s + 1 = 4 then .normal else .br 0,
         ⟨{ st with mem := (((st.mem.set! (s + (F + 36)) (UInt8.ofNat (s * 16 + a))).set! (F + 44)
            (st.mem.get! (F + 44) - UInt8.ofNat a)).set! (s + (F + 40))
            (UInt8.ofNat (if a = 13 then s * 16 + 13 else s * 16 + (13 - kr)))) }, ls', []⟩) := by
  set L1 := (ls.set 1 (.i32 (BitVec.ofNat 32 (s * 16)))).set 8 (.i32 (BitVec.ofNat 32 (s * 16 + 13)))
    with hL1
  have hhead : ∀ r, Runs env (.block .empty ([.block .empty ((List.range' 1 12).flatMap aceChunk ++
      kCheck)] ++ foundPath) :: suitTail) ⟨st, L1, []⟩ r → Runs env f8suit ⟨st, ls, []⟩ r := by
    intro r hr
    rw [f8suit_eq]
    simp only [suitHead, List.cons_append, List.nil_append, List.singleton_append]
    have hlen1 : 1 < ls.length := by omega
    have hlen8 : 8 < (ls.set 1 (.i32 (BitVec.ofNat 32 (s * 16)))).length := by simp; omega
    wstep [hl5]
    wstep
    wstep
    wstep [hlen1]
    wstep
    wstep
    rw [or_small (by omega)]
    wstep [hlen8]
    exact hr
  -- the locals after the head
  have hL1len : L1.length = ls.length := by simp [hL1]
  have hL1_1 : L1[1]? = some (.i32 (BitVec.ofNat 32 (s * 16))) := by
    rw [hL1, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  have hL1_8 : L1[8]? = some (.i32 (BitVec.ofNat 32 (s * 16 + 13))) := by
    rw [hL1, List.getElem?_set_self (by simp; omega)]
  have hL1o : ∀ i, i ≠ 1 → i ≠ 8 → L1[i]? = ls[i]? := fun i h1 h8 => by
    rw [hL1, List.getElem?_set_ne (Ne.symm h8), List.getElem?_set_ne (Ne.symm h1)]
  have hL1_2 := (hL1o 2 (by omega) (by omega)).trans hl2
  have hL1_4 := (hL1o 4 (by omega) (by omega)).trans hl4
  have hL1_5 := (hL1o 5 (by omega) (by omega)).trans hl5
  have hL1_7 := (hL1o 7 (by omega) (by omega)).trans hl7
  have hL1_13 := (hL1o 13 (by omega) (by omega)).trans hl13
  have hL1_15 := (hL1o 15 (by omega) (by omega)).trans hl15
  have hglob : 2098752 ≤ st.mem.size := by omega
  have hlen1 : 1 < ls.length := by omega
  have hlen3 : 3 < ls.length := by omega
  have hlen5 : 5 < ls.length := by omega
  have hlen7 : 7 < ls.length := by omega
  have hlen8 : 8 < ls.length := by omega
  by_cases ha13 : a = 13
  · subst ha13
    have hK := hfree 13 (by omega) (le_refl _)
    unfold wfree at hK
    have hcpK := hcp 13 (by omega) (le_refl _)
    refine ⟨(((L1.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + 13)))).set 1
      (.i32 (BitVec.ofNat 32 (s * 16 + 13)))).set 7 (.i32 (BitVec.ofNat 32 (s * 16 + 14 + 16)))).set
      5 (.i32 (BitVec.ofNat 32 (s + 1))), ?len, ?oth, ?l5, ?l7, ?run⟩
    case run =>
      apply hhead
      apply Runs.block_head (np := 0) (nr := 0) (by rfl)
      · apply Runs.block_head (np := 0) (nr := 0) (by rfl)
        · apply (chunks_run env st L1 s (F + 16) 13 hs (by omega) hsz hglob
            (fun v h1 h2 => hcp v h1 (by omega)) hL1_1 hL1_4 (by omega) hfree (fun h => by omega)
            kCheck 12 1 rfl (le_refl _) (by omega)).1 (by omega)
          simp only [kCheck]
          iterate 9 wstep [List.getElem?_set_ne, List.getElem?_set_self, List.length_set, hL1len,
            hL1_8, hL1_4, hlen3]
          simp only [Nat.not_lt.2 hK, decide_false, Bool.false_eq_true, if_false]
          refine Runs.br_if_not (s := []) ?h0 ?rest
          case h0 => rfl
          case rest =>
            iterate 16 wstep [List.getElem?_set_ne, List.getElem?_set_self, List.length_set, hL1len,
              hL1_2, hL1_5, hL1_7, hL1_13, hlen1, hlen3]
            exact Runs.br_head _
        · rfl
      · simp only [afterBlock, suitTail, List.take_zero, List.drop_zero, List.nil_append,
          List.append_nil, if_true]
        rw [show s * 16 + 14 - 1 = s * 16 + 13 by omega, show (s * 16 + 13) % 16 = 13 by omega]
        iterate 15 wstep [List.getElem?_set_ne, List.getElem?_set_self, List.length_set, hL1len,
          hL1_5, hL1_7, hL1_15, hlen1, hlen3, hlen5, hlen7]
        by_cases hs4 : s + 1 = 4
        · simp only [hs4, if_true, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            if_false]
          refine Runs.br_if_not (s := []) ?h1 ?nl
          case h1 => rfl
          case nl => exact Runs.nil _
        · simp only [hs4, if_false, ne_eq, not_false_eq_true, decide_true, if_true]
          refine Runs.br_if_taken (v := 1) (s := []) ?_ (by decide)
          rfl
    case len => simp [hL1len]
    case oth =>
      intro i h1 h3 h5 h7 h8
      rw [List.getElem?_set_ne (Ne.symm h5), List.getElem?_set_ne (Ne.symm h7),
        List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h3)]
      exact hL1o i h1 h8
    case l5 => rw [List.getElem?_set_self (by simp; omega)]
    case l7 =>
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
      congr 3; ring
  · have ha' : a < 13 := by omega
    -- the scan stops at value `a + 1`
    have hB : Runs env ((List.range' 1 12).flatMap aceChunk ++ kCheck) ⟨st, L1, []⟩
        (.br 0, ⟨st, L1.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + (a + 1)))), []⟩) := by
      by_cases ha12 : a < 12
      · exact (chunks_run env st L1 s (F + 16) a hs (by omega) hsz hglob
          (fun v h1 h2 => hcp v h1 (by omega)) hL1_1 hL1_4 (by omega) hfree (fun h => hstop ha')
          kCheck 12 1 rfl (le_refl _) (by omega)).2 ha12
      · obtain rfl : a = 12 := by omega
        have hK := hstop ha'
        unfold wfree at hK
        have hcpK := hcp 13 (by omega) (le_refl _)
        apply (chunks_run env st L1 s (F + 16) 12 hs (by omega) hsz hglob
          (fun v h1 h2 => hcp v h1 (by omega)) hL1_1 hL1_4 (by omega) hfree (fun h => by omega)
          kCheck 12 1 rfl (le_refl _) (by omega)).1 (le_refl _)
        simp only [kCheck]
        iterate 9 wstep [List.getElem?_set_ne, List.getElem?_set_self, List.length_set, hL1len,
          hL1_8, hL1_4, hlen3]
        simp only [Nat.lt_of_not_le hK, decide_true, if_true]
        refine Runs.br_if_taken (v := 1) (s := []) ?_ (by decide)
        rfl
    refine ⟨(((((L1.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + (a + 1))))).set 1
      (.i32 (BitVec.ofNat 32 (s * 16 + a)))).set 3 (.i32 (BitVec.ofNat 32 (s * 16 + (13 - kr))))).set
      8 (.i32 (BitVec.ofNat 32 (s * 16 + (13 - kr) - 1)))).set 7
      (.i32 (BitVec.ofNat 32 (s * 16 + 14 + 16)))).set 5 (.i32 (BitVec.ofNat 32 (s + 1))),
      ?len, ?oth, ?l5, ?l7, ?run⟩
    case run =>
      apply hhead
      apply Runs.block_head (np := 0) (nr := 0) (by rfl)
      · apply Runs.block_head (np := 0) (nr := 0) (by rfl) hB
        simp only [afterBlock, foundPath, List.take_zero, List.drop_zero, List.nil_append,
          List.append_nil]
        iterate 16 wstep [List.getElem?_set_ne, List.getElem?_set_self, List.length_set, hL1len,
          hL1_2, hL1_5, hL1_13, hlen1, hlen3]
        rw [show s * 16 + (a + 1) - 1 = s * 16 + a by omega, show (s * 16 + a) % 16 = a by omega]
        -- the king walk, on the memory after the two stores
        set M1 := (st.mem.set! (s + (F + 36)) (UInt8.ofNat (s * 16 + a))).set! (F + 44)
          (st.mem.get! (F + 44) - UInt8.ofNat a) with hM1
        have hM1s : M1.size = st.mem.size := by simp [hM1]
        have hM1g : ∀ x, x < F → M1.get! x = st.mem.get! x := fun x hx => by
          rw [hM1, ByteArray.get!_set!_ne _ _ _ _ (by omega), ByteArray.get!_set!_ne _ _ _ _ (by omega)]
        have hcp1 : ∀ v, 1 ≤ v → v ≤ 13 → (M1.get! (s * 16 + v + 2098624)).toNat < 16 :=
          fun v h1 h2 => by rw [hM1g _ (by omega)]; exact hcp v h1 h2
        have hwf : ∀ t, t ≤ 12 → (wfree M1 (F + 16) (s * 16 + (13 - t)) ↔
            wfree st.mem (F + 16) (s * 16 + (13 - t))) := fun t ht => by
          rw [hM1, wfree_set (by omega) (by omega) (by omega)
              (by rw [ByteArray.get!_set!_ne _ _ _ _ (by omega)]; exact hcp _ (by omega) (by omega)),
            wfree_set (by omega) (by omega) (by omega) (hcp _ (by omega) (by omega))]
        have hk := kingloop_run env { st with mem := M1 } s (F + 16) kr hs (by simp; omega)
          (by simp; omega) (by simp; omega) (by have := hkr ha'; omega) hcp1
          (fun t ht => (hwf t (by have := hkr ha'; omega)).2 (hkfree ha' t ht))
          (fun h => hkstop ha' ((hwf kr (by have := hkr ha'; omega)).1 h)) (kr - 0) 0
          ((L1.set 3 (.i32 (BitVec.ofNat 32 (s * 16 + (a + 1))))).set 1
            (.i32 (BitVec.ofNat 32 (s * 16 + a)))) rfl (by omega)
          (by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hL1_4)
          (by simp; omega)
          (by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hL1_8)
        refine Runs.cons hk ?_
        exact Runs.nil _
      · simp only [afterBlock, suitTail, List.append_nil, List.drop_zero, List.nil_append,
          if_neg ha13]
        iterate 15 wstep [List.getElem?_set_ne, List.getElem?_set_self, List.length_set, hL1len,
          hL1_5, hL1_7, hL1_15, hlen1, hlen3, hlen5, hlen7, hlen8]
        by_cases hs4 : s + 1 = 4
        · simp only [hs4, if_true, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            if_false]
          refine Runs.br_if_not (s := []) ?h1 ?nl
          case h1 => rfl
          case nl => exact Runs.nil _
        · simp only [hs4, if_false, ne_eq, not_false_eq_true, decide_true, if_true]
          refine Runs.br_if_taken (v := 1) (s := []) ?_ (by decide)
          rfl
    case len => simp [hL1len]
    case oth =>
      intro i h1 h3 h5 h7 h8
      rw [List.getElem?_set_ne (Ne.symm h5), List.getElem?_set_ne (Ne.symm h7),
        List.getElem?_set_ne (Ne.symm h8), List.getElem?_set_ne (Ne.symm h3),
        List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h3)]
      exact hL1o i h1 h8
    case l5 => rw [List.getElem?_set_self (by simp; omega)]
    case l7 =>
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
      congr 3; ring

theorem wfree_congr {M M0 : ByteArray} {F c : Nat} (hM : ∀ x, x < F + 36 → M.get! x = M0.get! x)
    (hc : c + 2098688 < F) (hcp : (M0.get! (c + 2098624)).toNat < 16) :
    wfree M (F + 16) c ↔ wfree M0 (F + 16) c := by
  unfold wfree
  rw [hM (c + 2098624) (by omega), hM (c + 2098688) (by omega), hM _ (by omega)]

theorem u8_sub_ofNat' (x : UInt8) {i : Nat} (h : i ≤ x.toNat) :
    (x - UInt8.ofNat i).toNat = x.toNat - i := by
  have := x.toNat_lt
  simp only [UInt8.toNat_sub, UInt8.toNat_ofNat']
  omega

/-- The ace runs of suits `s … 3`, summed. -/
def sumFrom (A : Nat → Nat) (s : Nat) : Nat := ((List.range' s (4 - s)).map A).sum

theorem sumFrom_succ (A : Nat → Nat) {s : Nat} (hs : s < 4) :
    sumFrom A s = A s + sumFrom A (s + 1) := by
  unfold sumFrom
  rw [show 4 - s = (4 - (s + 1)) + 1 by omega, List.range'_succ]; simp

theorem sumFrom_four (A : Nat → Nat) : sumFrom A 4 = 0 := by simp [sumFrom]

/-- The king card the loop stores for a suit. -/
def kcOf (A Kr : Nat → Nat) (s : Nat) : Nat := if A s = 13 then s * 16 + 13 else s * 16 + (13 - Kr s)

/-- The suit loop, from suit `s` on. -/
theorem suit_loop {σ} (env : Env σ) (st : Store σ) (M0 : ByteArray) (F : Nat) (A Kr : Nat → Nat)
    (hF : 2098812 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hA : ∀ s, s < 4 → A s ≤ 13)
    (hcp : ∀ s v, s < 4 → 1 ≤ v → v ≤ 13 → (M0.get! (s * 16 + v + 2098624)).toNat < 16)
    (hfree : ∀ s v, s < 4 → 1 ≤ v → v ≤ A s → wfree M0 (F + 16) (s * 16 + v))
    (hstop : ∀ s, s < 4 → A s < 13 → ¬ wfree M0 (F + 16) (s * 16 + (A s + 1)))
    (hkr : ∀ s, s < 4 → A s < 13 → Kr s ≤ 12 - A s)
    (hkfree : ∀ s, s < 4 → A s < 13 → ∀ t, t < Kr s → wfree M0 (F + 16) (s * 16 + (13 - t)))
    (hkstop : ∀ s, s < 4 → A s < 13 → ¬ wfree M0 (F + 16) (s * 16 + (13 - Kr s))) :
    ∀ n s (M : ByteArray) (ls : List Val), 4 - s = n + 1 → M.size = st.mem.size →
      F + 48 ≤ M.size → (∀ x, x < F + 36 → M.get! x = M0.get! x) →
      sumFrom A s ≤ (M.get! (F + 44)).toNat →
      ls[2]? = some (.i32 (BitVec.ofNat 32 F)) → ls[4]? = some (.i32 (BitVec.ofNat 32 (F + 16))) →
      ls[5]? = some (.i32 (BitVec.ofNat 32 s)) →
      ls[7]? = some (.i32 (BitVec.ofNat 32 (s * 16 + 14))) →
      ls[13]? = some (.i32 (BitVec.ofNat 32 (F + 36))) →
      ls[15]? = some (.i32 (BitVec.ofNat 32 (F + 40))) → 15 < ls.length →
      ∃ (Mf : ByteArray) (lsF : List Val), Mf.size = M.size ∧
        (∀ x, x < F + 36 ∨ F + 45 ≤ x → Mf.get! x = M.get! x) ∧
        (∀ s', s' < s → Mf.get! (s' + (F + 36)) = M.get! (s' + (F + 36)) ∧
          Mf.get! (s' + (F + 40)) = M.get! (s' + (F + 40))) ∧
        (∀ s', s ≤ s' → s' < 4 → Mf.get! (s' + (F + 36)) = UInt8.ofNat (s' * 16 + A s') ∧
          Mf.get! (s' + (F + 40)) = UInt8.ofNat (kcOf A Kr s')) ∧
        (Mf.get! (F + 44)).toNat = (M.get! (F + 44)).toNat - sumFrom A s ∧
        RunsI env (.loop .empty f8suit) ⟨{ st with mem := M }, ls, []⟩
          (.normal, ⟨{ st with mem := Mf }, lsF, []⟩) := by
  -- one iteration, on a memory that agrees with `M0` below the aces
  have step : ∀ s (M : ByteArray) (ls : List Val), s < 4 → M.size = st.mem.size →
      F + 48 ≤ M.size → (∀ x, x < F + 36 → M.get! x = M0.get! x) →
      ls[2]? = some (.i32 (BitVec.ofNat 32 F)) → ls[4]? = some (.i32 (BitVec.ofNat 32 (F + 16))) →
      ls[5]? = some (.i32 (BitVec.ofNat 32 s)) →
      ls[7]? = some (.i32 (BitVec.ofNat 32 (s * 16 + 14))) →
      ls[13]? = some (.i32 (BitVec.ofNat 32 (F + 36))) →
      ls[15]? = some (.i32 (BitVec.ofNat 32 (F + 40))) → 15 < ls.length →
      ∃ ls', ls'.length = ls.length ∧
        (∀ i, i ≠ 1 → i ≠ 3 → i ≠ 5 → i ≠ 7 → i ≠ 8 → ls'[i]? = ls[i]?) ∧
        ls'[5]? = some (.i32 (BitVec.ofNat 32 (s + 1))) ∧
        ls'[7]? = some (.i32 (BitVec.ofNat 32 ((s + 1) * 16 + 14))) ∧
        Runs env f8suit ⟨{ st with mem := M }, ls, []⟩
          (if s + 1 = 4 then .normal else .br 0,
           ⟨{ st with mem := (((M.set! (s + (F + 36)) (UInt8.ofNat (s * 16 + A s))).set! (F + 44)
              (M.get! (F + 44) - UInt8.ofNat (A s))).set! (s + (F + 40))
              (UInt8.ofNat (kcOf A Kr s))) }, ls', []⟩) := by
    intro s M ls hs hMs hMF hM hl2 hl4 hl5 hl7 hl13 hl15 hlen
    have hc : ∀ v, v ≤ 13 → s * 16 + v + 2098688 < F := fun v hv => by omega
    exact suit_iter env { st with mem := M } ls s F (A s) (Kr s) hs (hA s hs) hF hMF
      (by rw [hMs]; exact hsz)
      (fun v h1 h2 => by simp only; rw [hM _ (by omega)]; exact hcp s v hs h1 h2)
      (fun v h1 h2 => (wfree_congr hM (hc v (by have := hA s hs; omega))
        (hcp s v hs h1 (by have := hA s hs; omega))).2 (hfree s v hs h1 h2))
      (fun h hw => hstop s hs h ((wfree_congr hM (hc _ (by omega))
        (hcp s _ hs (by omega) (by omega))).1 hw))
      (hkr s hs)
      (fun h t ht => (wfree_congr hM (hc _ (by omega))
        (hcp s _ hs (by have := hkr s hs h; omega) (by omega))).2 (hkfree s hs h t ht))
      (fun h hw => hkstop s hs h ((wfree_congr hM (hc _ (by omega))
        (hcp s _ hs (by have := hkr s hs h; omega) (by omega))).1 hw))
      hl2 hl4 hl5 hl7 hl13 hl15 hlen
  -- what one iteration does to the memory
  have mem1 : ∀ s (M : ByteArray), s < 4 → F + 48 ≤ M.size → A s ≤ (M.get! (F + 44)).toNat →
      let M1 := ((M.set! (s + (F + 36)) (UInt8.ofNat (s * 16 + A s))).set! (F + 44)
        (M.get! (F + 44) - UInt8.ofNat (A s))).set! (s + (F + 40)) (UInt8.ofNat (kcOf A Kr s))
      M1.size = M.size ∧
      (∀ x, x ≠ s + (F + 36) → x ≠ F + 44 → x ≠ s + (F + 40) → M1.get! x = M.get! x) ∧
      M1.get! (s + (F + 36)) = UInt8.ofNat (s * 16 + A s) ∧
      M1.get! (s + (F + 40)) = UInt8.ofNat (kcOf A Kr s) ∧
      (M1.get! (F + 44)).toNat = (M.get! (F + 44)).toNat - A s := by
    intro s M hs hMF hus M1
    refine ⟨by simp [M1], fun x h1 h2 h3 => ?_, ?_, ?_, ?_⟩
    · simp only [M1]
      rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm h3), ByteArray.get!_set!_ne _ _ _ _ (Ne.symm h2),
        ByteArray.get!_set!_ne _ _ _ _ (Ne.symm h1)]
    · simp only [M1]
      rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), ByteArray.get!_set!_ne _ _ _ _ (by omega),
        ByteArray.get!_set!_same _ _ _ (by omega)]
    · simp only [M1]
      rw [ByteArray.get!_set!_same _ _ _ (by simp; omega)]
    · simp only [M1]
      rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), ByteArray.get!_set!_same _ _ _ (by simp; omega),
        u8_sub_ofNat' _ hus]
  intro n
  induction n with
  | zero =>
    intro s M ls hn hMs hMF hM hus hl2 hl4 hl5 hl7 hl13 hl15 hlen
    have hs : s = 3 := by omega
    have hsum : sumFrom A s = A s := by
      rw [sumFrom_succ A (by omega), show s + 1 = 4 by omega, sumFrom_four]; rfl
    obtain ⟨ls', -, -, -, -, hrun⟩ := step s M ls (by omega) hMs hMF hM hl2 hl4 hl5 hl7 hl13 hl15 hlen
    simp only [show s + 1 = 4 by omega, if_true] at hrun
    obtain ⟨h1s, h1o, h1a, h1k, h1u⟩ := mem1 s M (by omega) hMF (by omega)
    refine ⟨_, ls', h1s, fun x hx => h1o x (by omega) (by omega) (by omega),
      fun s' hs' => ⟨h1o _ (by omega) (by omega) (by omega), h1o _ (by omega) (by omega) (by omega)⟩,
      fun s' h1 h2 => by obtain rfl : s' = s := by omega
                         exact ⟨h1a, h1k⟩,
      by rw [h1u, hsum], by exact RunsI.of_eq (RunsI.loop_exit (np := 0) (nr := 0) (by rfl) hrun) rfl⟩
  | succ n ih =>
    intro s M ls hn hMs hMF hM hus hl2 hl4 hl5 hl7 hl13 hl15 hlen
    have hsum := sumFrom_succ A (show s < 4 by omega)
    obtain ⟨ls', hl's, hl'o, hl'5, hl'7, hrun⟩ :=
      step s M ls (by omega) hMs hMF hM hl2 hl4 hl5 hl7 hl13 hl15 hlen
    simp only [show s + 1 ≠ 4 by omega, if_false] at hrun
    obtain ⟨h1s, h1o, h1a, h1k, h1u⟩ := mem1 s M (by omega) hMF (by omega)
    obtain ⟨Mf, lsF, hfs, hfo, hfe, hfc, hfu, hloop⟩ := ih (s + 1) _ ls' (by omega)
      (by rw [h1s, hMs]) (by rw [h1s]; exact hMF)
      (fun x hx => by rw [h1o x (by omega) (by omega) (by omega)]; exact hM x hx)
      (by rw [h1u]; omega)
      (by rw [hl'o 2 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hl2)
      (by rw [hl'o 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hl4)
      hl'5 hl'7
      (by rw [hl'o 13 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hl13)
      (by rw [hl'o 15 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hl15)
      (by rw [hl's]; exact hlen)
    refine ⟨Mf, lsF, by rw [hfs, h1s], fun x hx => ?_, fun s' hs' => ?_, fun s' h1 h2 => ?_, ?_,
      by exact RunsI.loop_again (np := 0) (nr := 0) (by rfl) hrun hloop⟩
    · rw [hfo x hx, h1o x (by omega) (by omega) (by omega)]
    · obtain ⟨e1, e2⟩ := hfe s' (by omega)
      rw [e1, e2, h1o _ (by omega) (by omega) (by omega), h1o _ (by omega) (by omega) (by omega)]
      exact ⟨rfl, rfl⟩
    · by_cases hss : s' = s
      · subst hss
        obtain ⟨e1, e2⟩ := hfe s' (by omega)
        rw [e1, e2]; exact ⟨h1a, h1k⟩
      · exact hfc s' (by omega) h2
    · rw [hfu, h1u]; omega

end Wasm.SuitSim
