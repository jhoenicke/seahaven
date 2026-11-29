import Seahaven.Wasm.Func6Rec
import Seahaven.RecCheckRuns

/-!
# Func 6: one iteration of the pile loop

* `depth_zero_sim` / `depth_pos_sim`: `pDepth` (an empty pile leaves the iteration);
* `test_skip` / `test_pass`: `pTest`, `movable & ~solvable = 0` leaves the iteration
  (`andnot_iff` bridges the 32-bit test to Lean's `UInt16` one);
* `recBody_inv`: a successful Lean iteration is an empty pile, a pile that cannot move, or a
  move to a canonical, smaller child followed by the recursive call.
-/

namespace Wasm.Func6Iter

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry Func6KS Func6Prologue Func6Comp
  Func6PileCode Func6Dest Func6Movable Func6Move Func6DrainSpec Func6Rec

theorem depth_zero_sim {σ} (env : Env σ) (st : Store σ) (P pile : Nat) (p : PosType) (ls : List Val)
    (hp : pile < 10) (hd : (p.pileDepth.get ⟨pile, hp⟩).toNat = 0) (rest : List Instr)
    (hlen : ls.length = 35) (hl12 : ls[12]? = some (.i32 (BitVec.ofNat 32 pile)))
    (hl27 : ls[27]? = some (.i32 (BitVec.ofNat 32 (P + 4))))
    (hpos : PosAt st.mem P p) (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) :
    Runs env (pDepth ++ rest) ⟨st, ls, []⟩ (.br 0, ⟨st, ls.set 4 (.i32 0#32), []⟩) := by
  have hdm := hpos.pileDepth pile hp
  simp only [u8, readLE_one] at hdm
  simp only [pDepth, List.cons_append, List.nil_append]
  kstep [hl12, hlen]
  kstep [hl27, hlen]
  kstep [hlen]
  rw [show pile + (P + 4) = P + 4 + pile by omega]
  kstep [hlen, hdm, show (p.pileDepth[pile]'hp).toNat = 0 from hd]
  kstep [hlen]
  kstep [hlen]
  exact Runs.br_if_taken (s := []) (v := 1#32) (by simp) (by decide)

theorem depth_pos_sim {σ} (env : Env σ) (st : Store σ) (P pile : Nat) (p : PosType) (ls : List Val)
    (hp : pile < 10) (hd : 0 < (p.pileDepth.get ⟨pile, hp⟩).toNat) (rest : List Instr) (r : Signal × Cfg σ)
    (hlen : ls.length = 35) (hl12 : ls[12]? = some (.i32 (BitVec.ofNat 32 pile)))
    (hl27 : ls[27]? = some (.i32 (BitVec.ofNat 32 (P + 4))))
    (hl32 : ls[32]? = some (.i32 (BitVec.ofNat 32 (P + 14))))
    (hpos : PosAt st.mem P p) (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (h : Runs env rest ⟨st, (ls.set 4 (.i32 (BitVec.ofNat 32 (p.pileDepth.get ⟨pile, hp⟩).toNat))).set 5
      (.i32 (BitVec.ofNat 32 (p.pileFlute.get ⟨pile, hp⟩).toNat)), []⟩ r) :
    Runs env (pDepth ++ rest) ⟨st, ls, []⟩ r := by
  have hdm := hpos.pileDepth pile hp
  simp only [u8, readLE_one] at hdm
  have hfm := hpos.pileFlute pile hp
  simp only [u8, readLE_one] at hfm
  simp only [pDepth, List.cons_append, List.nil_append]
  kstep [hl12, hlen]
  kstep [hl27, hlen]
  kstep [hlen]
  rw [show pile + (P + 4) = P + 4 + pile by omega]
  kstep [hlen, hdm]
  kstep [hlen]
  kstep [hlen]
  have hne := ofNat32_ne (a := (p.pileDepth[pile]'hp).toNat) (b := 0)
    (lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)) (by decide) (by show (p.pileDepth.get ⟨pile, hp⟩).toNat ≠ 0; omega)
  apply Runs.br_if_not (s := []) (by simp only [beq_iff_eq]; rw [if_neg (fun h => hne (h.trans rfl))])
  kstep [hl12, hlen]
  kstep [hl32, hlen]
  kstep [hlen]
  rw [show pile + (P + 14) = P + 14 + pile by omega]
  kstep [hlen, hfm]
  kstep [hlen]
  exact h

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

theorem test_skip {σ} (env : Env σ) (st : Store σ) (mv w : UInt16) (ls : List Val) (rest : List Instr)
    (hlen : ls.length = 35) (hl9 : ls[9]? = some (.i32 (BitVec.ofNat 32 w.toNat)))
    (hz : mv &&& ~~~w = 0) :
    Runs env (pTest ++ rest) ⟨st, ls, [.i32 (BitVec.ofNat 32 mv.toNat)]⟩
      (.br 0, ⟨st, ls.set 34 (.i32 (BitVec.ofNat 32 mv.toNat)), []⟩) := by
  simp only [pTest, List.cons_append, List.nil_append]
  kstep [hlen]
  kstep [hl9, hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  rw [(andnot_iff mv w).2 hz]
  kstep [hlen]
  exact Runs.br_if_taken (s := []) (v := 1#32) (by simp) (by decide)

theorem test_pass {σ} (env : Env σ) (st : Store σ) (mv w : UInt16) (ls : List Val) (rest : List Instr)
    (r : Signal × Cfg σ)
    (hlen : ls.length = 35) (hl9 : ls[9]? = some (.i32 (BitVec.ofNat 32 w.toNat)))
    (hz : ¬ mv &&& ~~~w = 0)
    (h : Runs env rest ⟨st, ls.set 34 (.i32 (BitVec.ofNat 32 mv.toNat)), []⟩ r) :
    Runs env (pTest ++ rest) ⟨st, ls, [.i32 (BitVec.ofNat 32 mv.toNat)]⟩ r := by
  simp only [pTest, List.cons_append, List.nil_append]
  kstep [hlen]
  kstep [hl9, hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  have hne := fun h => hz ((andnot_iff mv w).1 h)
  kstep [hlen]
  apply Runs.br_if_not (s := []) (by simp only [beq_iff_eq]; rw [if_neg (fun h0 => hne (h0.trans rfl))])
  exact h

/-! ## The Lean iteration, inverted -/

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

/-! ## Lean helpers for the move branch -/

open SolverSpec in
theorem move_split (g : Globals) (p child : PosType) (pile : UInt32) (toPile : UInt8) (fk : UInt16)
    (hpile : pile.toNat < 10) (hwf : WellFormedLayout g) (hcan : IsCanonicalPos g p)
    (hd : 0 < (p.pileDepth.get ⟨pile.toNat, hpile⟩).toNat)
    (hb5 : (p.pileDepth.get ⟨pile.toNat, hpile⟩).toNat - 1 < 5)
    (hgd : EStateM.run (getDestination p pile) g = .ok toPile g)
    (hmove : (move pile toPile).run (g, p) = .ok fk (g, child)) :
    toPile.toNat ≤ 14 ∧ ∃ (fk1 : UInt16) (p1 : PosType),
      (removeFlute pile).run (g, moveDestPre pile toPile hpile p) = .ok fk1 (g, p1) ∧
      SolverInvMerged g p1 ∧
      Lean.Loop.forIn Lean.Loop.mk fk1 drainBody (g, p1) = .ok fk (g, child) := by
  obtain ⟨hvalid, hdv⟩ := destValid_of_getDest hwf hcan hpile hd hb5 hgd
  obtain ⟨_, htoPile14, -⟩ := hvalid
  have hready := moveDest_cleanupReady g p pile toPile hpile hwf hcan.toSolverInvMerged hd _ hb5 rfl hdv
  obtain ⟨fk1, p1, hrun1, hmerged1, -, -⟩ :=
    removeFlute_merged pile g (moveDestPre pile toPile hpile p) hpile hwf hready
  refine ⟨by omega, fk1, p1, hrun1, hmerged1, ?_⟩
  rw [moveDest_run_eq pile toPile g p hpile htoPile14] at hmove
  have hrun1' : Solver.removeFlute pile (g, moveDestPre pile toPile hpile p) = .ok fk1 (g, p1) := hrun1
  change (Solver.removeFlute pile >>= fun fk => Lean.Loop.forIn Lean.Loop.mk fk drainBody >>= fun r => pure r)
    (g, moveDestPre pile toPile hpile p) = .ok fk (g, child) at hmove
  simp only [bind, EStateM.bind, hrun1'] at hmove
  cases h : Lean.Loop.forIn Lean.Loop.mk fk1 drainBody (g, p1) with
  | ok a s => rw [h] at hmove; simpa [pure, EStateM.pure] using hmove
  | error e s => rw [h] at hmove; simp at hmove

open SolverSpec in
theorem sol_bridge (w comp mv fk cs : UInt16) (sh sv off : UInt8) (hsh : sh.toNat < 16) (hsv : sv.toNat < 16)
    (hidx : off.toNat + (cs &&& fk >>> sh.toUInt16).toNat < 100) :
    (w ||| (if (mv &&& (subsetAt (off.toNat + (cs &&& fk >>> sh.toUInt16).toNat) >>> sv.toUInt16)) &&& comp != 0
        then (mv &&& (subsetAt (off.toNat + (cs &&& fk >>> sh.toUInt16).toNat) >>> sv.toUInt16)) ||| comp
        else mv &&& (subsetAt (off.toNat + (cs &&& fk >>> sh.toUInt16).toNat) >>> sv.toUInt16))).toNat =
      Func6Rec.solNext w.toNat comp.toNat mv.toNat fk.toNat cs.toNat sh.toNat off.toNat sv.toNat := by
  have hs1 : (cs &&& fk >>> sh.toUInt16).toNat = cs.toNat &&& (fk.toNat >>> sh.toNat) := by
    simp [UInt16.toNat_and, UInt16.toNat_shiftRight, Nat.mod_eq_of_lt hsh]
  rw [hs1] at hidx ⊢
  have hsa : (subsetAt (off.toNat + (cs.toNat &&& (fk.toNat >>> sh.toNat)))).toNat =
      (subsetTable.toArray.getD (off.toNat + (cs.toNat &&& (fk.toNat >>> sh.toNat))) 0).toNat := by
    simp [subsetAt, Array.getD, Vector.get, hidx, Nat.min_eq_left (show off.toNat + (cs.toNat &&&
      (fk.toNat >>> sh.toNat)) ≤ 99 by omega)]
  unfold Func6Rec.solNext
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

end Wasm.Func6Iter
