import Seahaven.WebassemblyProof.MoveProof
import Seahaven.WebassemblyProof.SlotProof
import Seahaven.RecCheckRuns

/-!
# Lean-side facts for the `recCheck` simulation

Taken over from the proof of the emscripten build (they do not mention the wasm):
* `recBody_inv`: a successful pile-loop iteration is an empty pile, a pile that cannot move,
  or a move to a canonical, smaller child followed by the recursive call;
* `solNext`/`sol_bridge`: the new `solvable` as the code computes it;
* `recCheck_frame`: `recCheckSolvable` only writes the memo table;
* `andnot_iff`: the 32-bit test `movable & ~solvable` against Lean's `UInt16` one.
-/

namespace Seahaven.WebassemblyProof.RecLean

open Solver SolverSpec

/-- The new `solvable` after one move, as the code computes it. -/
def solNext (sol comp mv fk cs sh off sv : Nat) : Nat :=
  let cs' := cs &&& (fk >>> sh)
  let mv' := mv &&& ((subsetTable.toArray.getD (off + cs') 0).toNat >>> sv)
  sol ||| (if mv' &&& comp = 0 then 0 else comp) ||| mv'

theorem andnot_bv (a b : BitVec 16) :
    (a.setWidth 32 &&& (b.setWidth 32 ^^^ 4294967295#32)) = (a &&& ~~~b).setWidth 32 := by
  ext i hi
  have h1 : (4294967295#32)[i]'hi = true := by
    rw [show (4294967295#32 : BitVec 32) = BitVec.allOnes 32 from by decide, BitVec.getElem_allOnes]
  simp [BitVec.getElem_setWidth, BitVec.getElem_and, BitVec.getElem_xor]
  by_cases h16 : i < 16
  · simp [h16, h1]
  · simp [h16]
    intro h
    exact absurd h (by simp [BitVec.getLsbD_of_ge a i (by omega)])

theorem andnot_iff (a b : UInt16) :
    (BitVec.ofNat 32 a.toNat &&& (BitVec.ofNat 32 b.toNat ^^^ 4294967295#32) = 0#32) ↔ (a &&& ~~~b = 0) := by
  have ea : BitVec.ofNat 32 a.toNat = a.toBitVec.setWidth 32 := by apply BitVec.eq_of_toNat_eq; simp
  have eb : BitVec.ofNat 32 b.toNat = b.toBitVec.setWidth 32 := by apply BitVec.eq_of_toNat_eq; simp
  rw [ea, eb, andnot_bv]
  constructor
  · intro h
    apply UInt16.toBitVec_inj.1
    have := congrArg BitVec.toNat h
    simp at this
    rw [Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)] at this
    apply BitVec.eq_of_toNat_eq
    simpa using this
  · intro h
    have h2 : a.toBitVec &&& ~~~b.toBitVec = 0#16 := by
      have := congrArg UInt16.toBitVec h; simpa using this
    rw [h2]; rfl

theorem recBody_inv (p : PosType) (ki : KingInfo) (comp allk w : UInt16) (g₁ g₂ : Globals) (pile : Nat)
    (r : ForInStep UInt16) (hpile : pile < 10) (hwf : WellFormedLayout g₁) (hcan : IsCanonicalPos g₁ p)
    (hkiloc : PossibleKingsLocal p ki) (H : recBody recCheckSolvable p (closureInfoOf p) ki comp allk pile w g₁ = .ok r g₂) :
    let hidx : (UInt32.ofNat pile).toNat < 10 := by rw [ofNat_pile_toNat hpile]; exact hpile
    ((p.pileDepth.get ⟨(UInt32.ofNat pile).toNat, hidx⟩).toNat = 0 ∧ r = .yield w ∧ g₂ = g₁) ∨
    (0 < (p.pileDepth.get ⟨(UInt32.ofNat pile).toNat, hidx⟩).toNat ∧ ∃ (toPile : UInt8) (mv : UInt16),
      getDestination p (UInt32.ofNat pile) g₁ = .ok toPile g₁ ∧
      getMovable ki (closureInfoOf p).shiftValue (p.pileFlute.get ⟨(UInt32.ofNat pile).toNat, hidx⟩) toPile g₁
        = .ok mv g₁ ∧
      ((mv &&& ~~~w = 0 ∧ r = .yield w ∧ g₂ = g₁) ∨
       (mv &&& ~~~w ≠ 0 ∧ ∃ (fk : UInt16) (child : PosType) (cs : UInt16),
         (move (UInt32.ofNat pile) toPile).run (g₁, p) = .ok fk (g₁, child) ∧
         IsCanonicalPos g₁ child ∧ SolverSpec.DepthSum child < SolverSpec.DepthSum p ∧
         (recCheckSolvable child).run g₁ = .ok cs g₂ ∧
         (closureInfoOf child).offset.toNat + (cs &&& fk >>> (closureInfoOf child).shiftValue.toUInt16).toNat < 100 ∧
         r = (let mv' := mv &&& (subsetAt ((closureInfoOf child).offset.toNat +
                (cs &&& fk >>> (closureInfoOf child).shiftValue.toUInt16).toNat) >>>
                (closureInfoOf p).shiftValue.toUInt16)
              let sol := w ||| (if mv' &&& comp != 0 then mv' ||| comp else mv')
              if sol == allk then .done sol else .yield sol)))) := by
  intro hidx
  rw [recBody, bind_ok (vector_getE_apply p.pileDepth (UInt32.ofNat pile) g₁ hidx)] at H
  by_cases hdz : (p.pileDepth.get ⟨(UInt32.ofNat pile).toNat, hidx⟩ == 0) = true
  · rw [if_pos hdz] at H
    simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at H
    exact Or.inl ⟨by simpa using congrArg UInt8.toNat (beq_iff_eq.1 hdz), H.1.symm, H.2.symm⟩
  · rw [if_neg hdz] at H
    rw [bind_ok (vector_getE_apply p.pileFlute (UInt32.ofNat pile) g₁ hidx)] at H
    have hd : 0 < (p.pileDepth.get ⟨(UInt32.ofNat pile).toNat, hidx⟩).toNat := by
      rcases Nat.eq_zero_or_pos (p.pileDepth.get ⟨(UInt32.ofNat pile).toNat, hidx⟩).toNat with h | h
      · exact absurd (by simpa using UInt8.toNat_inj.1 (h.trans rfl.symm)) hdz
      · exact h
    have hb5 : (p.pileDepth.get ⟨(UInt32.ofNat pile).toNat, hidx⟩).toNat - 1 < 5 := by
      have := hcan.toSolverInvBase.pileDepth_bound ⟨(UInt32.ofNat pile).toNat, hidx⟩
      omega
    obtain ⟨toPile, hgd⟩ : ∃ tp : UInt8, getDestination p (UInt32.ofNat pile) g₁ = .ok tp g₁ := by
      rcases getDest_spec' hwf hcan hidx hd hb5 with ⟨-, h⟩ | ⟨n, -, -, -, -, h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    rw [bind_ok hgd] at H
    obtain ⟨mv, hmvrun, -⟩ := getMovable_run (g := g₁) ki
      (p.pileFlute.get ⟨(UInt32.ofNat pile).toNat, hidx⟩) toPile
      (hcan.toSolverInvBase.flute_pos ⟨(UInt32.ofNat pile).toNat, hidx⟩) hkiloc
    have hmvapp : getMovable ki (closureInfoOf p).shiftValue
        (p.pileFlute.get ⟨(UInt32.ofNat pile).toNat, hidx⟩) toPile g₁ = .ok mv g₁ := hmvrun
    rw [bind_ok hmvapp] at H
    refine Or.inr ⟨hd, toPile, mv, hgd, hmvapp, ?_⟩
    by_cases hnew : (mv &&& ~~~w != 0) = true
    · rw [if_pos hnew, bind_ok (show (get : EStateM Error Globals Globals) g₁ = .ok g₁ g₁ from rfl)] at H
      obtain ⟨hvalid, hdv⟩ := destValid_of_getDest hwf hcan hidx hd hb5 hgd
      obtain ⟨fk, p', hmove, hcan', hmeas⟩ :=
        SolverSpec.move_merged g₁ p (UInt32.ofNat pile) toPile hwf hcan hvalid hidx hb5 _ rfl hdv
      rw [hmove] at H
      dsimp only at H
      rw [bind_ok (show (set g₁ : EStateM Error Globals PUnit) g₁ = .ok PUnit.unit g₁ from rfl)] at H
      have hfp' : p'.freePiles.toNat ≤ 10 := by
        have h := freePiles_bound hcan'.toSolverInvMerged
        have : p'.freePiles.toInt = (p'.freePiles.toNat : Int) := rfl
        omega
      rw [bind_ok (closureInfos_getE_apply g₁ p' hfp')] at H
      cases hcs : recCheckSolvable p' g₁ with
      | error e t => rw [bind_error hcs] at H; exact absurd H (by simp)
      | ok cs g₃ =>
        rw [bind_ok hcs] at H
        have hoff : (closureInfoOf p').offset.toNat < 100 := by
          unfold closureInfoOf
          have hh : ∀ f : Fin 11, (closureInfos.get f).offset.toNat < 100 := by decide
          exact hh _
        have hcs' := (cs &&& fk >>> (closureInfoOf p').shiftValue.toUInt16).toNat_lt
        have hsum : ((closureInfoOf p').offset.toUInt32
              + (cs &&& fk >>> (closureInfoOf p').shiftValue.toUInt16).toUInt32).toNat
            = (closureInfoOf p').offset.toNat
              + (cs &&& fk >>> (closureInfoOf p').shiftValue.toUInt16).toNat := by
          rw [UInt32.toNat_add, UInt8.toNat_toUInt32, UInt16.toNat_toUInt32]
          omega
        by_cases h100 : (closureInfoOf p').offset.toNat
            + (cs &&& fk >>> (closureInfoOf p').shiftValue.toUInt16).toNat < 100
        · rw [bind_ok (vector_getE_apply subsetTable _ g₃ (by rw [hsum]; exact h100))] at H
          have hsa : subsetTable.get ⟨((closureInfoOf p').offset.toUInt32
              + (cs &&& fk >>> (closureInfoOf p').shiftValue.toUInt16).toUInt32).toNat, by rw [hsum]; exact h100⟩ =
              subsetAt ((closureInfoOf p').offset.toNat
                + (cs &&& fk >>> (closureInfoOf p').shiftValue.toUInt16).toNat) := by
            unfold subsetAt; congr 1; apply Fin.ext; simp only [hsum]; omega
          rw [hsa] at H
          split at H <;> split at H <;> simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at H <;>
            obtain ⟨rfl, rfl⟩ := H <;>
            exact Or.inr ⟨by simpa using hnew, fk, p', cs, hmove, hcan', hmeas, hcs, h100, by
              simp_all⟩
        · have hnone : subsetTable[((closureInfoOf p').offset.toUInt32
              + (cs &&& fk >>> (closureInfoOf p').shiftValue.toUInt16).toUInt32).toNat]? = none :=
            getElem?_neg _ _ (by rw [hsum]; exact h100)
          simp only [Vector.getE, hnone, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw,
            EStateM.throw] at H
          exact absurd H (by simp)
    · rw [if_neg hnew] at H
      simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at H
      refine Or.inl ⟨by simpa using hnew, H.1.symm, H.2.symm⟩

open SolverSpec in
theorem sol_bridge (w comp mv fk cs : UInt16) (sh sv off : UInt8) (hsh : sh.toNat < 16) (hsv : sv.toNat < 16)
    (hidx : off.toNat + (cs &&& fk >>> sh.toUInt16).toNat < 100) :
    (w ||| (if (mv &&& (subsetAt (off.toNat + (cs &&& fk >>> sh.toUInt16).toNat) >>> sv.toUInt16)) &&& comp != 0
        then (mv &&& (subsetAt (off.toNat + (cs &&& fk >>> sh.toUInt16).toNat) >>> sv.toUInt16)) ||| comp
        else mv &&& (subsetAt (off.toNat + (cs &&& fk >>> sh.toUInt16).toNat) >>> sv.toUInt16))).toNat =
      solNext w.toNat comp.toNat mv.toNat fk.toNat cs.toNat sh.toNat off.toNat sv.toNat := by
  have hs1 : (cs &&& fk >>> sh.toUInt16).toNat = cs.toNat &&& (fk.toNat >>> sh.toNat) := by
    simp [UInt16.toNat_and, UInt16.toNat_shiftRight, Nat.mod_eq_of_lt hsh]
  rw [hs1] at hidx ⊢
  have hsa : (subsetAt (off.toNat + (cs.toNat &&& (fk.toNat >>> sh.toNat)))).toNat =
      (subsetTable.toArray.getD (off.toNat + (cs.toNat &&& (fk.toNat >>> sh.toNat))) 0).toNat := by
    simp [subsetAt, Array.getD, Vector.get, hidx, Nat.min_eq_left (show off.toNat + (cs.toNat &&&
      (fk.toNat >>> sh.toNat)) ≤ 99 by omega)]
  unfold solNext
  simp only
  generalize hX : mv &&& (subsetAt (off.toNat + (cs.toNat &&& (fk.toNat >>> sh.toNat))) >>> sv.toUInt16) = X
  have hXn : X.toNat = mv.toNat &&& ((subsetTable.toArray.getD (off.toNat + (cs.toNat &&&
      (fk.toNat >>> sh.toNat))) 0).toNat >>> sv.toNat) := by
    rw [← hX]; simp [UInt16.toNat_and, UInt16.toNat_shiftRight, Nat.mod_eq_of_lt hsv, hsa]
  rw [← hXn]
  by_cases hc : X &&& comp = 0
  · have hcn : X.toNat &&& comp.toNat = 0 := by rw [← UInt16.toNat_and, hc]; rfl
    simp [hc, hcn, UInt16.toNat_or]
  · have hcn : ¬ X.toNat &&& comp.toNat = 0 := fun h => hc (UInt16.toNat_inj.1 (by rw [UInt16.toNat_and]; simpa using h))
    simp [hc, hcn, UInt16.toNat_or, Nat.lor_assoc, Nat.lor_comm comp.toNat]

/-- **`recCheckSolvable` only writes the memo table** (no soundness hypothesis needed). -/
theorem recCheck_frame : ∀ (n : Nat) (g g' : Globals) (p : PosType) (v : UInt16),
    SolverSpec.DepthSum p < n → WellFormedLayout g → IsCanonicalPos g p →
    (recCheckSolvable p).run g = .ok v g' → ∃ hm, g' = { g with hashmap := hm } := by
  intro n
  induction n with
  | zero => intro g g' p v h; omega
  | succ n ih =>
    intro g g' p v hds hwf hcan hrun
    have hfp : p.freePiles.toNat ≤ 10 := by
      have h := freePiles_bound hcan.toSolverInvMerged
      have : p.freePiles.toInt = (p.freePiles.toNat : Int) := rfl
      omega
    by_cases hz : p.hash = 0
    · rw [recCheck_run_hash_zero g p hz] at hrun
      obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj hrun
      exact ⟨g.hashmap, rfl⟩
    by_cases hfree : slotRead g p.hash = UInt8.ofNat FREESLOT
    · obtain ⟨⟨ki, hki, hkiloc, -⟩, ⟨comp, hcomp⟩⟩ := prologueRuns g p hwf hcan
      obtain ⟨gl, hloop, rfl⟩ := recCheck_run_loop_inv g g' p ki comp v hfp hz hfree hki hcomp hrun
      have hgl := forIn_inv (fun (_ : UInt16) (g₁ : Globals) => ∃ hm, g₁ = { g with hashmap := hm })
        (recBody recCheckSolvable p (closureInfoOf p) ki comp.toUInt16 (ki.possibleKings.get 0).toUInt16)
        (List.range 10)
        (fun a ha b g₁ r g₂ hP hb => by
          obtain ⟨hm₁, rfl⟩ := hP
          have hinv := recBody_inv p ki _ _ b _ g₂ a r (by simpa using ha) (hwf.set_hashmap hm₁)
            (hcan.set_hashmap hm₁) hkiloc hb
          simp only at hinv
          rcases hinv with ⟨-, -, rfl⟩ | ⟨-, -, -, -, -, ⟨-, -, rfl⟩ | ⟨-, fk, child, cs, -, hcanc, hdsc, hrec, -, -⟩⟩
          · exact ⟨hm₁, rfl⟩
          · exact ⟨hm₁, rfl⟩
          · obtain ⟨hm₂, rfl⟩ := ih _ g₂ child cs (by omega) (hwf.set_hashmap hm₁) hcanc hrec
            exact ⟨hm₂, rfl⟩)
        0 g v gl ⟨g.hashmap, rfl⟩ hloop
      obtain ⟨hm, rfl⟩ := hgl
      exact ⟨_, rfl⟩
    · rw [recCheck_run_cached g p hfp hz hfree] at hrun
      obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj hrun
      exact ⟨g.hashmap, rfl⟩


end Seahaven.WebassemblyProof.RecLean
