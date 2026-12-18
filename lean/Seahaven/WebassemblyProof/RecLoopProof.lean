import Seahaven.WebassemblyProof.RecProof
import Seahaven.WebassemblyProof.PreTest

/-!
# The pile loop of `recCheck`

One iteration (`iter_run`) against `recBody`, and the loop (`loop_run`) against
`forIn (List.range' i k)`.  Memory during the loop: `LFrame` — only the memo table and the
children's slots `[P + 48, P + 48 (m + 1))` differ from the memory at loop entry.
-/

namespace Seahaven.WebassemblyProof.RecLoopProof

open Wasm Solver SolverSpec Seahaven.Webassembly Layout Code Asm CleanupPileSim MoveAcesSim
  DrainSim SlotProof RecLean KingSpaceSim RecProof

theorem Runs.append_abrupt {σ} {env : Env σ} {is₁ is₂ : List Instr} {c c1 : Cfg σ} {sig : Signal}
    (h1 : Runs env is₁ c (sig, c1)) (hs : sig ≠ .normal) : Runs env (is₁ ++ is₂) c (sig, c1) := by
  induction is₁ generalizing c with
  | nil =>
    obtain ⟨f, hf⟩ := h1
    cases f with
    | zero => simp [execList] at hf
    | succ f =>
      simp [execList] at hf
      exact absurd hf.1.symm hs
  | cons i is ih =>
    obtain ⟨f, hf⟩ := h1
    cases f with
    | zero => simp [execList] at hf
    | succ f =>
      simp only [execList] at hf
      obtain ⟨⟨sig', c2⟩, h3, h4⟩ := Res.bind_eq_ok.1 hf
      cases sig' with
      | normal => exact Runs.cons ⟨f, h3⟩ (ih ⟨f, h4⟩)
      | br _ =>
        simp at h4; obtain ⟨rfl, rfl⟩ := h4
        exact Runs.cons_abrupt ⟨f, h3⟩ (by simp)
      | ret =>
        simp at h4; obtain ⟨rfl, rfl⟩ := h4
        exact Runs.cons_abrupt ⟨f, h3⟩ (by simp)

theorem hashAt_congr {M M' : ByteArray} {hm : Vector UInt16 BIG_HASH_SIZE} (h : HashAt M hm)
    (hc : ∀ a, 1472 ≤ a → a < 2098624 → M'.get! a = M.get! a) : HashAt M' hm := by
  intro i hi
  rw [← h i hi]
  simp only [u16, hashmapAddr]
  exact readLE_congr (fun j hj => hc _ (by omega) (by simp [BIG_HASH_SIZE] at hi; omega))

/-- During the pile loop only the memo table and the children's slots change. -/
def LFrame (P m : Nat) (M0 M : ByteArray) : Prop :=
  M.size = M0.size ∧ ∀ a, ¬ (1472 ≤ a ∧ a < 2098624) → ¬ (P + 48 ≤ a ∧ a < P + 48 * (m + 1)) →
    M.get! a = M0.get! a

theorem LFrame.refl (P m : Nat) (M : ByteArray) : LFrame P m M M := ⟨rfl, fun _ _ _ => rfl⟩

theorem LFrame.tables {P m : Nat} {M0 M : ByteArray} (h : LFrame P m M0 M) (ht : TablesAt M0)
    (hP : arenaAddr ≤ P) : TablesAt M := ht.congr fun a ha => h.2 a (by simp [hashmapAddr] at ha; omega) (by
      simp [hashmapAddr] at ha; simp [arenaAddr] at hP; omega)

theorem LFrame.layout {P m : Nat} {M0 M : ByteArray} {g : Globals} (h : LFrame P m M0 M)
    (hl : LayoutAt M0 g) (hP : arenaAddr ≤ P) : LayoutAt M g :=
  hl.congr h.1 fun a ha1 ha2 => h.2 a (by simp [card2pileAddr] at ha1; omega)
    (by simp [arenaAddr] at ha2 hP; omega)

theorem LFrame.pos {P m : Nat} {M0 M : ByteArray} {p : PosType} (h : LFrame P m M0 M)
    (hp : PosAt M0 P p) (hP : arenaAddr ≤ P) : PosAt M P p :=
  hp.congr fun a ha1 ha2 => h.2 a (by simp [arenaAddr] at hP; omega) (by omega)

theorem LFrame.ki {P m : Nat} {M0 M : ByteArray} {ki : KingInfo} (h : LFrame P m M0 M)
    (hk : KIAt M0 P ki) (hP : arenaAddr ≤ P) : KIAt M P ki := fun c hc => by
  rw [h.2 _ (by simp [arenaAddr] at hP; omega) (by omega)]; exact hk c hc

/-- The code's new `solvable` is Lean's. -/
theorem solW_eq_solNext (w comp mv fk cs nsh noff sh : Nat) (hnsh : nsh < 16) (hsh : sh < 16) :
    solW w comp mv fk cs nsh noff sh = solNext w comp mv fk cs nsh noff sh := by
  simp only [solW, solNext, Nat.mod_eq_of_lt hnsh, Nat.mod_eq_of_lt hsh, Nat.shiftRight_eq_div_pow]
  split <;> simp [Nat.lor_assoc, Nat.lor_comm]

theorem shift_lt (q : PosType) : (closureInfoOf q).shiftValue.toNat < 16 := by
  unfold closureInfoOf
  have hh : ∀ f : Fin 11, (closureInfos.get f).shiftValue.toNat < 16 := by decide
  exact hh _

theorem vget_eq {α n} (v : Vector α n) (i : Nat) (hi : i < 10) (h1 : (UInt32.ofNat i).toNat < n) (h2 : i < n) :
    v.get ⟨(UInt32.ofNat i).toNat, h1⟩ = v[i]'h2 := by
  have : (UInt32.ofNat i).toNat = i := ofNat_pile_toNat hi
  simp only [this]; rfl

theorem and_shr_toNat (cs fk : UInt16) (s : UInt8) (hs : s.toNat < 16) :
    (cs &&& fk >>> s.toUInt16).toNat = cs.toNat &&& fk.toNat / 2 ^ (s.toNat % 16) := by
  simp [UInt16.toNat_and, UInt16.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]

theorem subset_getD (X : Nat) (h : X < 100) : subsetTable.toArray.getD X 0 = subsetTable[X]'h := by
  simp [Array.getD, h]

theorem freePiles_le {g : Globals} {q : PosType} (h : IsCanonicalPos g q) : q.freePiles.toNat ≤ 10 := by
  have h := freePiles_bound h.toSolverInvMerged
  have : q.freePiles.toInt = (q.freePiles.toNat : Int) := rfl
  omega

/-- The pre-test's hypothesis for `rt_moves`, from `pre_ok`. -/
theorem hpre_of {g1 : Globals} {p : PosType} {ki : KingInfo} (hkic : KingInfoCorrect p ki)
    (hkiloc : PossibleKingsLocal p ki) {fl tp : UInt8} {mv w : UInt16} (h1 : 1 ≤ fl.toNat)
    (hgm : getMovable ki (closureInfoOf p).shiftValue fl tp g1 = .ok mv g1) :
    mv &&& ~~~w ≠ 0 → ∃ h5 : fl.toNat ≤ 5,
      (ki.possibleKings.get ⟨fl.toNat - 1, by omega⟩).toUInt16 &&& ~~~w ≠ 0 := fun hnew => by
  obtain ⟨mv', hrun', hloc'⟩ := getMovable_run (g := g1) ki fl tp h1 hkiloc
  have hrun : EStateM.run (getMovable ki (closureInfoOf p).shiftValue fl tp) g1 = .ok mv g1 := hgm
  rw [hrun] at hrun'
  obtain ⟨rfl, -⟩ := EStateM.Result.ok.inj hrun'
  exact PreTest.pre_ok hkic h1 hrun hloc' hnew

/-- **A pile with a new move**: the move, the recursion, and the new `solvable`. -/
theorem iter_move {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (P H ci m : Nat) (p : PosType) (ki : KingInfo) (comp : UInt8) (g1 : Globals) (M0 M : ByteArray)
    (IH : RecContract env m) (hwf1 : WellFormedLayout g1) (hcan1 : IsCanonicalPos g1 p)
    (hkic : KingInfoCorrect p ki) (hkiloc : PossibleKingsLocal p ki)
    (hds : DepthSum p < m + 1) (hP : arenaAddr ≤ P) (hPe : P + 48 * (m + 1) ≤ arenaEnd)
    (hs0 : M0.size = 2162688) (hlay0 : LayoutAt M0 g1) (htab0 : TablesAt M0) (hpos0 : PosAt M0 P p)
    (hki0 : KIAt M0 P ki)
    (i : Nat) (hi : i < 10) (w : UInt16) (g2 : Globals)
    (hfr : LFrame P m M0 M) (hhash : HashAt M g1.hashmap)
    (x8 x9 x10 x11 x13 x14 x15 : Val)
    (hd : 0 < (p.pileDepth[i]'hi).toNat) (tp : UInt8) (mv : UInt16)
    (hgd : getDestination p (UInt32.ofNat i) g1 = .ok tp g1)
    (hgm : getMovable ki (closureInfoOf p).shiftValue (p.pileFlute[i]'hi) tp g1 = .ok mv g1)
    (hnew : mv &&& ~~~w ≠ 0) (fk : UInt16) (child : PosType) (cs : UInt16)
    (hmove : (Solver.move (UInt32.ofNat i) tp).run (g1, p) = .ok fk (g1, child))
    (hcanc : IsCanonicalPos g1 child) (hdsc : DepthSum child < DepthSum p)
    (hrec : (recCheckSolvable child).run g1 = .ok cs g2)
    (h100 : (closureInfoOf child).offset.toNat +
      (cs &&& fk >>> (closureInfoOf child).shiftValue.toUInt16).toNat < 100) :
    ∃ (M' : ByteArray) (x8' x9' x10' x11' x13' x14' x15' : Val), LFrame P m M0 M' ∧ HashAt M' g2.hashmap ∧
      Runs env (rcTest ++ rcRec) ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat
          (ki.possibleKings.get 0).toNat comp.toNat w.toNat i x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩
        (if solW w.toNat comp.toNat mv.toNat fk.toNat cs.toNat (closureInfoOf child).shiftValue.toNat
            (closureInfoOf child).offset.toNat (closureInfoOf p).shiftValue.toNat
            = (ki.possibleKings.get 0).toNat then .br 2 else .normal,
          ⟨{ st with mem := M' }, rl P H ci (closureInfoOf p).shiftValue.toNat (ki.possibleKings.get 0).toNat
            comp.toNat (solW w.toNat comp.toNat mv.toNat fk.toNat cs.toNat (closureInfoOf child).shiftValue.toNat
            (closureInfoOf child).offset.toNat (closureInfoOf p).shiftValue.toNat) i
            x8' x9' x10' x11' (P + 48) x13' x14' x15' 255, []⟩) := by
  have hs : M.size = 2162688 := by rw [hfr.1, hs0]
  have hP' : 2098816 ≤ P := hP
  have hPe' : P + 48 * (m + 1) ≤ 2101312 := hPe
  have hlay := hfr.layout hlay0 hP
  have htab := hfr.tables htab0 hP
  have hpos := hfr.pos hpos0 hP
  have hkiat := hfr.ki hki0 hP
  have hfl1 : 1 ≤ (p.pileFlute[i]'hi).toNat := hcan1.toSolverInvBase.flute_pos ⟨i, hi⟩
  -- the test
  have hRT := rt_moves env hmod st M P H ci (ki.possibleKings.get 0).toNat comp.toNat i w x8 x9 x10 x11
    x13 x14 x15 g1 p ki tp mv hs hP' (by omega) hpos hkiat htab hlay (realCards_of_wf hwf1)
    (pileIdx_of_wf hwf1) hi hd hfl1 hgd hgm (hpre_of hkic hkiloc hfl1 hgm)
  dsimp only at hRT
  have hT := hRT.2 hnew
  -- the copy
  have hiu := ofNat_pile_toNat hi
  have hidx : (UInt32.ofNat i).toNat < 10 := by rw [hiu]; exact hi
  have hd' : 0 < (p.pileDepth.get ⟨(UInt32.ofNat i).toNat, hidx⟩).toNat := by
    rw [vget_eq _ _ hi]; exact hd
  have hb5 : (p.pileDepth.get ⟨(UInt32.ofNat i).toNat, hidx⟩).toNat - 1 < 5 := by
    have := hcan1.toSolverInvBase.pileDepth_bound ⟨(UInt32.ofNat i).toNat, hidx⟩; omega
  obtain ⟨hvalid, hdv⟩ := destValid_of_getDest hwf1 hcan1 hidx hd' hb5 hgd
  have hcin : ∀ k, k < 36 → (copyBytes M (P + 48) P 36).get! (P + 48 + k) = M.get! (P + k) :=
    fun k hk => copyBytes_in M _ _ _ k (by omega) (by omega) hk
  have hcout : ∀ a, a < P + 48 ∨ P + 48 + 36 ≤ a → (copyBytes M (P + 48) P 36).get! a = M.get! a :=
    fun a ha => copyBytes_out M _ _ _ a (by omega) (by omega) ha
  have hcs : (copyBytes M (P + 48) P 36).size = M.size := copyBytes_size M _ _ _ (by omega) (by omega)
  -- the move
  obtain ⟨fk', child', M2, hrun', -, -, hcallM, hpos2, hout2⟩ := MoveProof.move_sim env hmod
    { st with mem := copyBytes M (P + 48) P 36 } g1 p (P + 48) (UInt32.ofNat i) tp hwf1 hcan1 hvalid
    hidx hb5 _ rfl hdv
    (hlay.congr hcs fun a _ ha => hcout a (Or.inl (by simp [arenaAddr] at ha; omega)))
    (htab.congr fun a ha => hcout a (Or.inl (by simp [hashmapAddr] at ha; omega)))
    (PosAt.copy hpos hcin) (by simp [arenaAddr]; omega) (by rw [memBytes_eq]; omega)
  rw [hrun'] at hmove
  obtain ⟨hfk, hmv2⟩ := EStateM.Result.ok.inj hmove
  obtain ⟨-, hch⟩ := Prod.mk.inj hmv2
  rw [hiu, hfk] at hcallM
  rw [hch] at hpos2
  have hM2 : ∀ a, a < P + 48 ∨ P + 84 ≤ a → M2.get! a = M.get! a :=
    fun a ha => (hout2.2 a ha).trans (hcout a ha)
  have hs2 : M2.size = 2162688 := by rw [hout2.1, hcs, hs]
  have hlay2 : LayoutAt M2 g1 :=
    hlay.congr (by rw [hout2.1, hcs]) fun a _ ha => hM2 a (Or.inl (by simp [arenaAddr] at ha; omega))
  have htab2 : TablesAt M2 := htab.congr fun a ha => hM2 a (Or.inl (by simp [hashmapAddr] at ha; omega))
  have hhash2 : HashAt M2 g1.hashmap := hashAt_congr hhash fun a _ ha => hM2 a (Or.inl (by omega))
  -- the recursion
  obtain ⟨M3, hcallR, hhash3, hrw3⟩ := IH g1 child cs g2 { st with mem := M2 } (P + 48) (by omega) hwf1
    hcanc hrec (by simp [arenaAddr]; omega) (by simp [arenaEnd, arenaAddr, slotSize, arenaSlots]; omega)
    hlay2 htab2 hhash2 hpos2
  have hBIG : 1472 + 2 * BIG_HASH_SIZE = 2098624 := rfl
  have hM3 : ∀ a, ¬ (1472 ≤ a ∧ a < 2098624) → ¬ (P + 84 ≤ a ∧ a < P + 48 + 48 * m) →
      M3.get! a = M2.get! a := fun a h1 h2 => hrw3.2 a (by rw [hBIG]; exact h1) (by omega)
  have hs3 : M3.size = 2162688 := by rw [hrw3.1, hs2]
  have htab3 : TablesAt M3 := htab2.congr fun a ha => by
    simp [hashmapAddr] at ha; exact hM3 a (by omega) (by omega)
  have hnfp11 := freePiles_le hcanc
  have hci := htab3.closureInfos child.freePiles.toNat (by omega)
  have hnsh : M3.get! (child.freePiles.toNat * 3 + 1040) = (closureInfoOf child).shiftValue := by
    rw [closureInfoOf_eq child hnfp11]
    exact get!_of_u8 (by rw [show child.freePiles.toNat * 3 + 1040 = closureInfosAddr + 3 * child.freePiles.toNat
      by simp [closureInfosAddr]; omega]; exact hci.1)
  have hnoff : M3.get! (child.freePiles.toNat * 3 + 1042) = (closureInfoOf child).offset := by
    rw [closureInfoOf_eq child hnfp11]
    exact get!_of_u8 (by rw [show child.freePiles.toNat * 3 + 1042 = closureInfosAddr + 3 * child.freePiles.toNat + 2
      by simp [closureInfosAddr]; omega]; exact hci.2.2)
  have hsh' := shift_lt child
  rw [and_shr_toNat cs fk _ hsh'] at h100
  have hsub := htab3.subsetTable _ h100
  rw [← subset_getD _ h100] at hsub
  simp only [u16, subsetTableAddr] at hsub
  rw [show 1088 + 2 * ((closureInfoOf child).offset.toNat + (cs.toNat &&& fk.toNat / 2 ^ ((closureInfoOf child).shiftValue.toNat % 16)))
    = ((closureInfoOf child).offset.toNat + (cs.toNat &&& fk.toNat / 2 ^ ((closureInfoOf child).shiftValue.toNat % 16))) * 2 + 1088
    by omega] at hsub
  obtain ⟨x14', x15', hR⟩ := rr_run env hmod st M M2 M3 P H ci (closureInfoOf p).shiftValue.toNat
    (ki.possibleKings.get 0).toNat comp.toNat w.toNat i (p.pileFlute[i]'hi).toNat tp.toNat mv.toNat x11 x13 x14 x15
    fk cs child.freePiles (closureInfoOf child).shiftValue (closureInfoOf child).offset hs hP' (by omega)
    mv.toNat_lt w.toNat_lt comp.toNat_lt (shift_lt p) (UInt8.toNat_lt _) hcallM
    (hpos2.get_freePiles) hs2 hs3 hnfp11 hcallR hnsh hsh' hnoff h100 hsub
  refine ⟨M3, _, _, _, _, _, x14', x15', ⟨by rw [hs3, hs0], fun a h1 h2 => ?_⟩, hhash3,
    Runs.append hT hR⟩
  rw [hM3 a h1 (by omega), hM2 a (by omega)]
  exact hfr.2 a h1 h2

/-- The loop's counter and back edge. -/
def rcTail : List Instr := rcLoop.drop 1

theorem rcLoop_eq : rcLoop = .block .empty (rcTest ++ rcRec) :: rcTail := rfl

theorem tail_run {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P H ci sh allk comp sol i : Nat)
    (x8 x9 x10 x11 x13 x14 x15 : Val) (hi : i < 10) :
    Runs env rcTail ⟨{ st with mem := M }, rl P H ci sh allk comp sol i x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩
      (if i + 1 < 10 then .br 0 else .normal,
        ⟨{ st with mem := M }, rl P H ci sh allk comp sol (i + 1) x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩) := by
  simp only [rcTail, rcLoop, asm, List.drop, rl]
  iterate 6 hstep
  by_cases h : i + 1 < 10
  · simp only [h, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)

def iterSig : ForInStep UInt16 → Nat → Signal
  | .yield _, i => if i + 1 < 10 then .br 0 else .normal
  | .done _, _ => .br 1

def iterPile : ForInStep UInt16 → Nat → Nat
  | .yield _, i => i + 1
  | .done _, i => i

/-- **One pile-loop iteration** against `recBody`: a `yield` continues with the next pile (`br 0`
back to the loop while piles are left), a `done` leaves the loop (`br 1`). -/
theorem iter_run {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (P H ci m : Nat) (p : PosType) (ki : KingInfo) (comp : UInt8) (g0 : Globals) (M0 M : ByteArray)
    (IH : RecContract env m) (hwf0 : WellFormedLayout g0) (hcan0 : IsCanonicalPos g0 p)
    (hkiloc : PossibleKingsLocal p ki) (hkic : KingInfoCorrect p ki)
    (hds : DepthSum p < m + 1) (hP : arenaAddr ≤ P) (hPe : P + 48 * (m + 1) ≤ arenaEnd)
    (hs0 : M0.size = 2162688) (hlay0 : LayoutAt M0 g0) (htab0 : TablesAt M0) (hpos0 : PosAt M0 P p)
    (hki0 : KIAt M0 P ki)
    (i : Nat) (hi : i < 10) (w : UInt16) (hm : Vector UInt16 BIG_HASH_SIZE) (r : ForInStep UInt16)
    (g2 : Globals) (hfr : LFrame P m M0 M) (hhash : HashAt M hm)
    (x8 x9 x10 x11 x13 x14 x15 : Val)
    (hb : recBody recCheckSolvable p (closureInfoOf p) ki comp.toUInt16 (ki.possibleKings.get 0).toUInt16
      i w { g0 with hashmap := hm } = .ok r g2) :
    ∃ (M' : ByteArray) (x8' x9' x10' x11' x13' x14' x15' : Val) (hm' : Vector UInt16 BIG_HASH_SIZE),
      g2 = { g0 with hashmap := hm' } ∧ LFrame P m M0 M' ∧ HashAt M' hm' ∧
      Runs env rcLoop ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat
          (ki.possibleKings.get 0).toNat comp.toNat w.toNat i x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩
        (iterSig r i, ⟨{ st with mem := M' }, rl P H ci (closureInfoOf p).shiftValue.toNat
          (ki.possibleKings.get 0).toNat comp.toNat r.value.toNat (iterPile r i)
          x8' x9' x10' x11' (P + 48) x13' x14' x15' 255, []⟩) := by
  have hwf1 := hwf0.set_hashmap hm
  have hcan1 := hcan0.set_hashmap hm
  have hlay1 : LayoutAt M0 { g0 with hashmap := hm } :=
    ⟨hlay0.size, hlay0.pos2card, hlay0.card2pile, hlay0.card2depth⟩
  have hs : M.size = 2162688 := by rw [hfr.1, hs0]
  have hP' : 2098816 ≤ P := hP
  have hPe' : P + 48 * (m + 1) ≤ 2101312 := hPe
  have hpos := hfr.pos hpos0 hP
  have hinv := recBody_inv p ki _ _ w _ g2 i r hi hwf1 hcan1 hkiloc hb
  simp only at hinv
  -- no move: `rcTest` branches to the end of the block
  have nomove : ∀ y8 y9 y10 : Val, r = .yield w → g2 = { g0 with hashmap := hm } →
      Runs env rcTest ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat
          (ki.possibleKings.get 0).toNat comp.toNat w.toNat i x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩
        (.br 0, ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat
          (ki.possibleKings.get 0).toNat comp.toNat w.toNat i y8 y9 y10 x11 (P + 48) x13 x14 x15 255, []⟩) →
      ∃ (M' : ByteArray) (x8' x9' x10' x11' x13' x14' x15' : Val) (hm' : Vector UInt16 BIG_HASH_SIZE),
      g2 = { g0 with hashmap := hm' } ∧ LFrame P m M0 M' ∧ HashAt M' hm' ∧
      Runs env rcLoop ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat
          (ki.possibleKings.get 0).toNat comp.toNat w.toNat i x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩
        (iterSig r i, ⟨{ st with mem := M' }, rl P H ci (closureInfoOf p).shiftValue.toNat
          (ki.possibleKings.get 0).toNat comp.toNat r.value.toNat (iterPile r i)
          x8' x9' x10' x11' (P + 48) x13' x14' x15' 255, []⟩) := by
    intro y8 y9 y10 hr hg hT
    subst hr hg
    refine ⟨M, y8, y9, y10, x11, x13, x14, x15, hm, rfl, hfr, hhash, ?_⟩
    rw [rcLoop_eq]
    simp only [iterSig, iterPile, ForInStep.value]
    exact Runs.block_head (np := 0) (nr := 0) rfl (Runs.append_abrupt hT (by simp))
      (tail_run env st M P H ci _ _ _ _ i y8 y9 y10 x11 x13 x14 x15 hi)
  rcases hinv with ⟨hd0, hr, hg⟩ | ⟨hd, tp, mv, hgd, hgm, ⟨h0, hr, hg⟩ | ⟨hnew, fk, child, cs, hmove, hcanc, hdsc, hrec, h100, hr⟩⟩
  · rw [vget_eq _ _ hi _ hi] at hd0
    have hd0' : p.pileDepth[i]'hi = 0 := UInt8.toNat_inj.1 (by rw [hd0]; rfl)
    exact nomove x8 x9 x10 hr hg (rt_empty env st M P H ci _ _ _ _ i x8 x9 x10 x11 x13 x14 x15 p hs hP'
      (by omega) hpos hi hd0')
  · rw [vget_eq _ _ hi _ hi] at hd hgm
    have hRT := rt_moves env hmod st M P H ci (ki.possibleKings.get 0).toNat comp.toNat i w x8 x9 x10 x11
      x13 x14 x15 _ p ki tp mv hs hP' (by omega) hpos (hfr.ki hki0 hP) (hfr.tables htab0 hP)
      (hfr.layout hlay1 hP) (realCards_of_wf hwf1) (pileIdx_of_wf hwf1) hi hd
      (hcan1.toSolverInvBase.flute_pos ⟨i, hi⟩) hgd hgm
      (hpre_of hkic hkiloc (hcan1.toSolverInvBase.flute_pos ⟨i, hi⟩) hgm)
    dsimp only at hRT
    obtain ⟨y9, y10, hT⟩ := hRT.1 h0
    exact nomove _ y9 y10 hr hg hT
  · rw [vget_eq _ _ hi _ hi] at hd hgm
    obtain ⟨M', x8', x9', x10', x11', x13', x14', x15', hfr', hhash', hRun⟩ := iter_move env hmod st P H ci m p
      ki comp _ M0 M IH hwf1 hcan1 hkic hkiloc hds hP hPe hs0 hlay1 htab0 hpos0 hki0 i hi w g2 hfr hhash
      x8 x9 x10 x11 x13 x14 x15 hd tp mv hgd hgm hnew fk child cs hmove hcanc hdsc hrec h100
    obtain ⟨hm', hg2⟩ := recCheck_frame m _ g2 child cs (by omega) hwf1 hcanc hrec
    rw [hg2] at hhash'
    clear nomove hb
    have hsolEq : solW w.toNat comp.toNat mv.toNat fk.toNat cs.toNat (closureInfoOf child).shiftValue.toNat
        (closureInfoOf child).offset.toNat (closureInfoOf p).shiftValue.toNat =
        (w ||| (if (mv &&& (subsetAt ((closureInfoOf child).offset.toNat + (cs &&& fk >>>
          (closureInfoOf child).shiftValue.toUInt16).toNat) >>> (closureInfoOf p).shiftValue.toUInt16)) &&&
            comp.toUInt16 != 0
          then (mv &&& (subsetAt ((closureInfoOf child).offset.toNat + (cs &&& fk >>>
            (closureInfoOf child).shiftValue.toUInt16).toNat) >>> (closureInfoOf p).shiftValue.toUInt16))
            ||| comp.toUInt16
          else mv &&& (subsetAt ((closureInfoOf child).offset.toNat + (cs &&& fk >>>
            (closureInfoOf child).shiftValue.toUInt16).toNat) >>> (closureInfoOf p).shiftValue.toUInt16))).toNat := by
      rw [solW_eq_solNext _ _ _ _ _ _ _ _ (shift_lt child) (shift_lt p),
        sol_bridge _ _ _ _ _ _ _ _ (shift_lt child) (shift_lt p) h100]
      simp
    generalize (w ||| (if (mv &&& (subsetAt ((closureInfoOf child).offset.toNat + (cs &&& fk >>>
          (closureInfoOf child).shiftValue.toUInt16).toNat) >>> (closureInfoOf p).shiftValue.toUInt16)) &&&
            comp.toUInt16 != 0
          then (mv &&& (subsetAt ((closureInfoOf child).offset.toNat + (cs &&& fk >>>
            (closureInfoOf child).shiftValue.toUInt16).toNat) >>> (closureInfoOf p).shiftValue.toUInt16))
            ||| comp.toUInt16
          else mv &&& (subsetAt ((closureInfoOf child).offset.toNat + (cs &&& fk >>>
            (closureInfoOf child).shiftValue.toUInt16).toNat) >>> (closureInfoOf p).shiftValue.toUInt16))) = sol
      at hsolEq hr
    rw [hsolEq] at hRun
    subst hr
    refine ⟨M', x8', x9', x10', x11', x13', x14', x15', hm', hg2, hfr', hhash', ?_⟩
    rw [rcLoop_eq]
    by_cases hsa : sol = (ki.possibleKings.get 0).toUInt16
    · have hn : sol.toNat = (ki.possibleKings.get 0).toNat := by rw [hsa]; simp
      rw [if_pos hn] at hRun
      simp only [hsa, BEq.rfl, if_true, iterSig, iterPile, ForInStep.value]
      rw [hsa] at hRun
      exact Runs.block_head (np := 0) (nr := 0) rfl hRun rfl
    · have hn : sol.toNat ≠ (ki.possibleKings.get 0).toNat := fun h => hsa (UInt16.toNat_inj.1 (by simpa using h))
      rw [if_neg hn] at hRun
      have hb' : (sol == (ki.possibleKings.get 0).toUInt16) = false := by simpa using hsa
      simp only [hb', Bool.false_eq_true, if_false, iterSig, iterPile, ForInStep.value]
      exact Runs.block_head (np := 0) (nr := 0) rfl hRun
        (tail_run env st M' P H ci _ _ _ _ i x8' x9' x10' x11' x13' x14' x15' hi)

/-- **The pile loop** against `forIn (List.range' i k)`: it ends normally (all piles done) or by a
branch out of the loop (`allkings` reached). -/
theorem loop_run {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (P H ci m : Nat) (p : PosType) (ki : KingInfo) (comp : UInt8) (g0 : Globals) (M0 : ByteArray)
    (IH : RecContract env m) (hwf0 : WellFormedLayout g0) (hcan0 : IsCanonicalPos g0 p)
    (hkiloc : PossibleKingsLocal p ki) (hkic : KingInfoCorrect p ki)
    (hds : DepthSum p < m + 1) (hP : arenaAddr ≤ P) (hPe : P + 48 * (m + 1) ≤ arenaEnd)
    (hs0 : M0.size = 2162688) (hlay0 : LayoutAt M0 g0) (htab0 : TablesAt M0) (hpos0 : PosAt M0 P p)
    (hki0 : KIAt M0 P ki) :
    ∀ k i (w : UInt16) (hm : Vector UInt16 BIG_HASH_SIZE) (M : ByteArray) (x8 x9 x10 x11 x13 x14 x15 : Val)
      (v : UInt16) (gl : Globals),
      i + k = 10 → 0 < k → LFrame P m M0 M → HashAt M hm →
      forIn (List.range' i k) w (recBody recCheckSolvable p (closureInfoOf p) ki comp.toUInt16
        (ki.possibleKings.get 0).toUInt16) { g0 with hashmap := hm } = .ok v gl →
      ∃ (M' : ByteArray) (sig : Signal) (pile : Nat) (y8 y9 y10 y11 y13 y14 y15 : Val)
        (hm' : Vector UInt16 BIG_HASH_SIZE),
        gl = { g0 with hashmap := hm' } ∧ LFrame P m M0 M' ∧ HashAt M' hm' ∧ (sig = .normal ∨ sig = .br 0) ∧
        RunsI env (.loop .empty rcLoop) ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat
            (ki.possibleKings.get 0).toNat comp.toNat w.toNat i x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩
          (sig, ⟨{ st with mem := M' }, rl P H ci (closureInfoOf p).shiftValue.toNat
            (ki.possibleKings.get 0).toNat comp.toNat v.toNat pile y8 y9 y10 y11 (P + 48) y13 y14 y15 255, []⟩) := by
  intro k
  induction k with
  | zero => intros; omega
  | succ k ihk =>
    intro i w hm M x8 x9 x10 x11 x13 x14 x15 v gl hik hk hfr hhash hrun
    have hi : i < 10 := by omega
    rw [List.range'_succ, List.forIn_cons] at hrun
    simp only [bind, EStateM.bind] at hrun
    cases hba : recBody recCheckSolvable p (closureInfoOf p) ki comp.toUInt16
        (ki.possibleKings.get 0).toUInt16 i w { g0 with hashmap := hm } with
    | error e g'' => rw [hba] at hrun; simp at hrun
    | ok r g2 =>
      rw [hba] at hrun
      obtain ⟨M', x8', x9', x10', x11', x13', x14', x15', hm', hg2, hfr', hhash', hR⟩ := iter_run env hmod st
        P H ci m p ki comp g0 M0 M IH hwf0 hcan0 hkiloc hkic hds hP hPe hs0 hlay0 htab0 hpos0 hki0 i hi w hm r g2
        hfr hhash x8 x9 x10 x11 x13 x14 x15 hba
      cases r with
      | done c =>
        simp only [pure, EStateM.pure] at hrun
        obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hrun
        simp only [iterSig, iterPile, ForInStep.value] at hR
        exact ⟨M', .br 0, i, x8', x9', x10', x11', x13', x14', x15', hm', hg2, hfr', hhash', Or.inr rfl,
          (RunsI.loop_out (np := 0) (nr := 0) (k := 0) (bt := .empty) rfl hR).of_eq rfl⟩
      | yield c =>
        simp only [iterSig, iterPile, ForInStep.value] at hR
        subst hg2
        replace hrun : forIn (List.range' (i + 1) k) c (recBody recCheckSolvable p (closureInfoOf p) ki
          comp.toUInt16 (ki.possibleKings.get 0).toUInt16) { g0 with hashmap := hm' } = .ok v gl := hrun
        by_cases hk0 : k = 0
        · subst hk0
          rw [List.range'_zero, List.forIn_nil] at hrun
          simp only [pure, EStateM.pure] at hrun
          obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hrun
          rw [if_neg (by omega)] at hR
          exact ⟨M', .normal, i + 1, x8', x9', x10', x11', x13', x14', x15', hm', rfl, hfr', hhash', Or.inl rfl,
            (RunsI.loop_exit (np := 0) (nr := 0) (bt := .empty) rfl hR).of_eq rfl⟩
        · rw [if_pos (by omega)] at hR
          obtain ⟨M'', sig, pile, y8, y9, y10, y11, y13, y14, y15, hm'', hgl, hfr'', hhash'', hsig, hL⟩ :=
            ihk (i + 1) c hm' M' x8' x9' x10' x11' x13' x14' x15' v gl (by omega) (by omega) hfr' hhash' hrun
          exact ⟨M'', sig, pile, y8, y9, y10, y11, y13, y14, y15, hm'', hgl, hfr'', hhash'', hsig,
            RunsI.loop_again (np := 0) (nr := 0) rfl hR hL⟩

/-- The memo write and the answer. -/
theorem post_run {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ) (M M'' : ByteArray)
    (P H ci sh allk comp pile : Nat) (v : UInt16) (key : UInt32) (hH : H = key.toNat)
    (y8 y9 y10 y11 y13 y14 y15 : Val)
    (hcall : Calls env fSetSlot [.i32 (BitVec.ofNat 32 key.toNat), .i32 (BitVec.ofNat 32 v.toNat)]
      { st with mem := M } ([], { st with mem := M'' })) :
    Runs env rcPost ⟨{ st with mem := M }, rl P H ci sh allk comp v.toNat pile y8 y9 y10 y11 (P + 48) y13 y14 y15 255, []⟩
      (.normal, ⟨{ st with mem := M'' }, rl P H ci sh allk comp v.toNat pile y8 y9 y10 y11 (P + 48) y13 y14 y15 255,
        [.i32 (BitVec.ofNat 32 v.toNat)]⟩) := by
  subst hH
  simp only [rcPost, rl, asm]
  iterate 2 hstep
  refine Runs.cons (RunsI.call (setSlot_ftype hmod) hcall) ?_
  simp only [List.drop, List.reverse_nil, List.nil_append,
    List.length_cons, List.length_nil]
  hstep
  exact Runs.nil _

/-- **One more level of recursion.** -/
theorem recContract_succ {σ} (env : Env σ) (hmod : env.module = solverModule) (m : Nat)
    (IH : RecContract env m) : RecContract env (m + 1) := by
  intro g p v g' st P hds hwf hcan hrun hP hPe hlay htab hhash hpos
  have hs : st.mem.size = 2162688 := hlay.size
  have hP' : 2098816 ≤ P := hP
  have hPe' : P + 48 * (m + 1) ≤ 2101312 := hPe
  have hfp := freePiles_le hcan
  suffices hR : ∃ (mem' : ByteArray) (vs : List Val) (sig : Signal), Runs env Code.recCheck.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 P)] ++ Code.recCheck.toFunc.locals.map ValType.default, []⟩
      (sig, ⟨{ st with mem := mem' }, vs, [.i32 (BitVec.ofNat 32 v.toNat)]⟩) ∧
      HashAt mem' g'.hashmap ∧ RWrite P (m + 1) st.mem mem' by
    obtain ⟨mem', vs, sig, hR, h1, h2⟩ := hR
    exact ⟨mem', Calls.func (by rw [hmod]; decide) (recCheck_func hmod) (recCheck_type hmod) hR, h1, h2⟩
  rw [recCheck_locals, recCheck_body]
  by_cases hz : p.hash = 0
  · rw [recCheck_run_hash_zero g p hz] at hrun
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hrun
    exact ⟨st.mem, _, .ret, Runs.append_abrupt (entry_zero env st P p hs hP' (by omega) hpos hz) (by simp),
      hhash, ⟨rfl, fun _ _ _ => rfl⟩⟩
  by_cases hfree : slotRead g p.hash = UInt8.ofNat FREESLOT
  · -- the search
    have h255 : (slotRead g p.hash).toNat = 255 := by rw [hfree]; rfl
    obtain ⟨⟨ki, hki, hkiloc, hkic⟩, ⟨comp, hcomp⟩⟩ := prologueRuns g p hwf hcan
    obtain ⟨gl, hloop, hg'⟩ := recCheck_run_loop_inv g g' p ki comp v hfp hz hfree hki hcomp hrun
    obtain ⟨M1, hO1, hkiat1, hpre⟩ := rc_pre env hmod st P p g ki comp hs hP' (by omega) hpos htab hfp hki
      hcomp p.hash.toNat 255
    have htab1 := hO1.tables htab hP'
    have hpos1 := hO1.pos hpos
    have hs1 : M1.size = 2162688 := by rw [hO1.1, hs]
    have hlay1 : LayoutAt M1 g :=
      hlay.congr hO1.1 fun a _ ha => hO1.2 a (Or.inl (by simp [arenaAddr] at ha; omega))
    have hhash1 : HashAt M1 g.hashmap := hashAt_congr hhash fun a _ ha => hO1.2 a (Or.inl (by omega))
    rw [List.range_eq_range'] at hloop
    obtain ⟨M', sig, pile, y8, y9, y10, y11, y13, y14, y15, hm', hgl, hfr', hhash', hsig, hL⟩ :=
      loop_run env hmod st P p.hash.toNat (p.freePiles.toNat * 3) m p ki comp g M1 IH hwf hcan hkiloc hkic hds hP
        hPe hs1 hlay1 htab1 hpos1 hkiat1 10 0 0 g.hashmap M1 z z z z z z z v gl (by omega) (by omega)
        (LFrame.refl _ _ _) hhash1 hloop
    have hhashL : HashAt M' gl.hashmap := by rw [hgl]; exact hhash'
    have hsM' : M'.size = 2162688 := by rw [hfr'.1, hs1]
    obtain ⟨M'', hcallS, hhashS, hsS, hfrS⟩ := setSlot_sim env hmod { st with mem := M' } gl p.hash v
      (by rw [memBytes_eq]; exact hsM') hhashL
    have hpost := post_run env hmod st M' M'' P p.hash.toNat (p.freePiles.toNat * 3)
      (closureInfoOf p).shiftValue.toNat (ki.possibleKings.get 0).toNat comp.toNat pile v p.hash rfl
      y8 y9 y10 y11 y13 y14 y15 hcallS
    refine ⟨M'', rl P p.hash.toNat (p.freePiles.toNat * 3) (closureInfoOf p).shiftValue.toNat
      (ki.possibleKings.get 0).toNat comp.toNat v.toNat pile y8 y9 y10 y11 (P + 48) y13 y14 y15 255, .normal, ?_,
      by rw [hg']; exact hhashS, ⟨?_, fun a h1 h2 => ?_⟩⟩
    · refine entry_pre env hmod st P p g hs hP' (by omega) hpos htab hhash hz hfp _ _ ?_
      rw [h255]
      simp only [ne_eq, not_true_eq_false, if_false]
      refine MoveSim.skip_if ?_
      refine Runs.append hpre ?_
      rcases hsig with rfl | rfl
      · exact Runs.block_head (np := 0) (nr := 0) rfl (Runs.cons hL (Runs.nil _)) hpost
      · exact Runs.block_head (np := 0) (nr := 0) rfl (Runs.cons_abrupt hL (by simp)) hpost
    · rw [hsS, hfr'.1, hO1.1]
    · have hE := slotEntry_lt p.hash
      have hBIG : BIG_HASH_SIZE = 1048576 := rfl
      rw [hBIG] at hE h1
      rw [hfrS a (by omega), hfr'.2 a (by omega) (by omega), hO1.2 a (by omega)]
  · -- a memo hit
    rw [recCheck_run_cached g p hfp hz hfree] at hrun
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hrun
    have hne : (slotRead g p.hash).toNat ≠ 255 := fun h => hfree (UInt8.toNat_inj.1 (by rw [h]; rfl))
    have hv : (slotRead g p.hash).toUInt16.toNat = (slotRead g p.hash).toNat := by simp
    rw [hv]
    refine ⟨st.mem, rl P p.hash.toNat (p.freePiles.toNat * 3) (closureInfoOf p).shiftValue.toNat 0 0 0 0
      z z z z 0 z z z (slotRead g p.hash).toNat, .ret,
      entry_pre env hmod st P p g hs hP' (by omega) hpos htab hhash hz hfp _ _ ?_,
      hhash, ⟨rfl, fun _ _ _ => rfl⟩⟩
    rw [if_pos hne]
    refine MoveSim.ret_then (v := 1#32) (by decide) ?_
    simp only [rl]
    hstep
    exact Runs.cons_abrupt (RunsI.return_ _) (by simp)

/-- **`recCheck` refines `recCheckSolvable`**, at every depth. -/
theorem recContract {σ} (env : Env σ) (hmod : env.module = solverModule) : ∀ n, RecContract env n := by
  intro n
  induction n with
  | zero => intro g p v g' st P hds; omega
  | succ m ih => exact recContract_succ env hmod m ih

end Seahaven.WebassemblyProof.RecLoopProof
