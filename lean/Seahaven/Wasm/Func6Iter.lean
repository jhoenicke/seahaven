import Seahaven.Wasm.Func6Rec
import Seahaven.RecCheckRuns

/-!
# Func 6: one iteration of the pile loop

* `depth_zero_sim` / `depth_pos_sim`: `pDepth` (an empty pile leaves the iteration);
* `test_skip` / `test_pass`: `pTest`, `movable & ~solvable = 0` leaves the iteration
  (`andnot_iff` bridges the 32-bit test to Lean's `UInt16` one);
* `recBody_inv`: a successful Lean iteration is an empty pile, a pile that cannot move, or a
  move to a canonical, smaller child followed by the recursive call;
* `iter_sim`: **one iteration**, against `recBody`, given the drain (`DrainSim6`), the contract at
  the smaller depth bound (`ContractAt env m`); `recCheck_frame` gives the Lean frame.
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

/-! ## One iteration -/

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

theorem HashAt.congr6 {M M' : ByteArray} {hm : Vector UInt16 BIG_HASH_SIZE} (h : HashAt M hm)
    (hc : ∀ a, 1472 ≤ a → a < 2098624 → M'.get! a = M.get! a) : HashAt M' hm := by
  intro i hi
  rw [← h i hi]
  simp only [u16, hashmapAddr]
  exact readLE_congr (fun j hj => hc _ (by omega) (by simp [BIG_HASH_SIZE] at hi; omega))

theorem TablesAt.congr6 {M M' : ByteArray} (h : TablesAt M) (hc : ∀ a, a < 1472 → M'.get! a = M.get! a) :
    TablesAt M' where
  bits2grlex i hi := by rw [MidSim.u8_congr (hc _ (by simp [bits2grlexAddr]; omega))]; exact h.bits2grlex i hi
  grlex2bits i hi := by rw [MidSim.u8_congr (hc _ (by simp [grlex2bitsAddr]; omega))]; exact h.grlex2bits i hi
  closureInfos i hi := by
    rw [MidSim.u8_congr (hc _ (by simp [closureInfosAddr]; omega)),
      MidSim.u8_congr (hc _ (by simp [closureInfosAddr]; omega)), MidSim.u8_congr (hc _ (by simp [closureInfosAddr]; omega))]
    exact h.closureInfos i hi
  subsetTable i hi := by
    rw [show u16 M' (subsetTableAddr + 2 * i) = u16 M (subsetTableAddr + 2 * i) from
      readLE_congr (fun j hj => hc _ (by simp [subsetTableAddr]; omega))]
    exact h.subsetTable i hi
  pileHashes i hi := by
    rw [show u32 M' (pileHashesAddr + 4 * i) = u32 M (pileHashesAddr + 4 * i) from
      readLE_congr (fun j hj => hc _ (by simp [pileHashesAddr]; omega))]
    exact h.pileHashes i hi
  kingOnPileMap i hi := by
    rw [show u16 M' (kingOnPileMapAddr + 2 * i) = u16 M (kingOnPileMapAddr + 2 * i) from
      readLE_congr (fun j hj => hc _ (by simp [kingOnPileMapAddr]; omega))]
    exact h.kingOnPileMap i hi
  componentTable i hi := by
    rw [MidSim.u8_congr (hc _ (by simp [componentTableAddr]; omega))]; exact h.componentTable i hi

theorem movableVal_lt (ki : KingInfo) (sv fl tp : Nat) : movableVal ki sv fl tp < 256 := by
  have h1 := (ki.possibleKings.toArray.getD (fl - 1) 0).toNat_lt
  have h0 := (ki.possibleKings.toArray.getD fl 0).toNat_lt
  unfold movableVal
  split_ifs
  · omega
  · exact h1
  · exact Nat.or_lt_two_pow (n := 8) h0 (lt_of_le_of_lt Nat.and_le_left h1)
  · exact h0

/-- The signal an iteration leaves the iteration block with. -/
def iterSig : ForInStep UInt16 → Signal
  | .done _ => .br 0
  | .yield _ => .normal

theorem value_ite (c : Prop) [Decidable c] (S : UInt16) :
    (if c then ForInStep.done S else ForInStep.yield S).value = S := by
  split <;> rfl

theorem after_iter {σ} {env : Env σ} (S allk : UInt16) (st : Store σ) (L : List Val) :
    afterBlock env [] 0 [] (if S.toNat = allk.toNat then .br 1 else .br 0) ⟨st, L, []⟩
      (iterSig (if (S == allk) = true then .done S else .yield S), ⟨st, L, []⟩) := by
  by_cases hb : S = allk
  · rw [if_pos (congrArg UInt16.toNat hb), if_pos (beq_iff_eq.2 hb)]
    rfl
  · rw [if_neg (fun h => hb (UInt16.toNat_inj.1 h)), if_neg (fun h => hb (beq_iff_eq.1 h))]
    exact Runs.nil _

theorem iter_sim {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun2 : env.module.funcs[0]? = some SolverCode.func2)
    (hty2 : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (hdrain : DrainSim6) (m : Nat) (hIH : ContractAt env m)
    (st : Store σ) (g₁ g₂ : Globals) (p : PosType) (ki : KingInfo) (comp allk w : UInt16) (pile : Nat)
    (r : ForInStep UInt16) (P F : Nat) (M : ByteArray) (ls : List Val)
    (hwf : WellFormedLayout g₁) (hcan : IsCanonicalPos g₁ p) (hkiloc : PossibleKingsLocal p ki)
    (hreal : ∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g₁.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g₁.pos2card[q]'hq)[dd]'hd).toNat < 64)
    (hDS : SolverSpec.DepthSum p ≤ m) (hpile : pile < 10) (hcomp : comp.toNat < 256) (hallk : allk.toNat < 256)
    (H : recBody recCheckSolvable p (closureInfoOf p) ki comp allk pile w g₁ = .ok r g₂)
    (hSPg : st.globals = #[.i32 (BitVec.ofNat 32 F)])
    (hF : 2099400 + 48 * m ≤ F) (hFP : F + 48 ≤ P) (hP : P + 36 ≤ stackTop)
    (hMs : stackTop ≤ M.size) (hsz : M.size < 2 ^ 32)
    (hpos : PosAt M P p) (hlay : LayoutAt M g₁) (htab : TablesAt M) (hhm : HashAt M g₁.hashmap)
    (hki : ∀ c, c < 6 → M.get! (F + 40 + c) = ki.possibleKings.toArray.getD c 0)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F))) (hl9 : ls[9]? = some (.i32 (BitVec.ofNat 32 w.toNat)))
    (hl12 : ls[12]? = some (.i32 (BitVec.ofNat 32 pile)))
    (hl15 : ls[15]? = some (.i32 (BitVec.ofNat 32 allk.toNat)))
    (hl16 : ls[16]? = some (.i32 (BitVec.ofNat 32 comp.toNat)))
    (hl17 : ls[17]? = some (.i32 (BitVec.ofNat 32 (F + 4))))
    (hl19 : ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))))
    (hl20 : ls[20]? = some (.i32 (BitVec.ofNat 32 (F + 14))))
    (hl26 : ls[26]? = some (.i32 (BitVec.ofNat 32 (closureInfoOf p).shiftValue.toNat)))
    (hl27 : ls[27]? = some (.i32 (BitVec.ofNat 32 (P + 4))))
    (hl28 : ls[28]? = some (.i32 (BitVec.ofNat 32 (F + 28))))
    (hl29 : ls[29]? = some (.i32 (BitVec.ofNat 32 (F + 24))))
    (hl32 : ls[32]? = some (.i32 (BitVec.ofNat 32 (P + 14))))
    (hl33 : ls[33]? = some (.i32 (BitVec.ofNat 32 (F + 18)))) :
    (∃ hm, g₂ = { g₁ with hashmap := hm }) ∧
    ∃ (M' : ByteArray) (ls' : List Val),
      Runs env [.block .empty pIter] ⟨{ st with mem := M }, ls, []⟩ (iterSig r, ⟨{ st with mem := M' }, ls', []⟩) ∧
      ls'.length = 35 ∧ ls'[9]? = some (.i32 (BitVec.ofNat 32 r.value.toNat)) ∧
      M'.size = M.size ∧ HashAt M' g₂.hashmap ∧
      ∀ a, ¬ (F6Writable F m a ∨ (F ≤ a ∧ a < F + 36)) → M'.get! a = M.get! a := by
  unfold stackTop at hP hMs
  have hfin : ∀ {α : Type} (v : Vector α 10), v.get ⟨(UInt32.ofNat pile).toNat, by rw [ofNat_pile_toNat hpile]; exact hpile⟩ =
      v.get ⟨pile, hpile⟩ := fun v => congrArg v.get (Fin.ext (ofNat_pile_toNat hpile))
  have hinv := recBody_inv p ki comp allk w g₁ g₂ pile r hpile hwf hcan hkiloc H
  simp only at hinv
  rcases hinv with ⟨hd0, rfl, hg⟩ | ⟨hd, toPile, mv, hgd, hmv, hrest⟩
  · -- an empty pile
    subst hg
    refine ⟨⟨g₂.hashmap, rfl⟩, M, ls.set 4 (.i32 0#32), ?_, by simp [hlen], by simpa [List.getElem?_set] using hl9,
      rfl, hhm, fun _ _ => rfl⟩
    apply Runs.block_head (np := 0) (nr := 0) (by rfl) (sig := .br 0)
    · simp only [pIter, List.append_assoc]
      exact depth_zero_sim env _ P pile p ls hpile (by rw [hfin] at hd0; exact hd0) _ hlen hl12 hl27
        hpos (by simp only; omega) hsz
    · simp only [afterBlock, iterSig, List.take_zero, List.drop_zero, List.append_nil]
      exact Runs.nil _
  · -- a nonempty pile: destination, movable set
    rw [hfin] at hd
    have hpu : (UInt32.ofNat pile).toNat < 10 := by rw [ofNat_pile_toNat hpile]; exact hpile
    have hdep5 := hcan.toSolverInvBase.pileDepth_bound ⟨pile, hpile⟩
    generalize hL1 : (ls.set 4 (.i32 (BitVec.ofNat 32 (p.pileDepth.get ⟨pile, hpile⟩).toNat))).set 5
      (.i32 (BitVec.ofNat 32 (p.pileFlute.get ⟨pile, hpile⟩).toNat)) = L1
    have hL1k : ∀ k, k ≠ 4 → k ≠ 5 → L1[k]? = ls[k]? := fun k h4 h5 => by
      rw [← hL1]; simp [List.getElem?_set, Ne.symm h4, Ne.symm h5]
    have hL1len : L1.length = 35 := by rw [← hL1]; simp [hlen]
    have hMP : P + 36 ≤ M.size := by omega
    obtain ⟨tp', L2, hgd', R2, hL2len, hL2k⟩ := gdest_sim env { st with mem := M } P (UInt32.ofNat pile) g₁ p L1
      hwf hcan hpu (by rw [hfin]; exact hd) hpos hlay (by simp only; omega) (by simp only; omega) hsz hL1len
      (by rw [← hL1, hfin]; simp [hlen]) (by rw [hL1k 12 (by decide) (by decide), hl12, ofNat_pile_toNat hpile])
      (by rw [hL1k 19 (by decide) (by decide), hl19]) (by rw [hL1k 27 (by decide) (by decide), hl27])
    have htp : toPile = tp' := by
      have := hgd.symm.trans hgd'
      exact (EStateM.Result.ok.inj this).1
    subst htp
    obtain ⟨hvalid, -⟩ := destValid_of_getDest hwf hcan hpu (by rw [hfin]; exact hd)
      (by rw [hfin]; omega) hgd
    obtain ⟨_, htp14, -⟩ := hvalid
    have hfl1 := hcan.toSolverInvBase.flute_pos ⟨pile, hpile⟩
    have hsv16 : (closureInfoOf p).shiftValue.toNat < 16 := by
      unfold closureInfoOf
      have hh : ∀ f : Fin 11, (closureInfos.get f).shiftValue.toNat < 16 := by decide
      exact hh _
    generalize hL3 : L2.set 1 (.i32 (BitVec.ofNat 32 toPile.toNat)) = L3
    have hL3k : ∀ k, k ≠ 1 → k ≠ 3 → k ≠ 4 → k ≠ 5 → L3[k]? = ls[k]? := fun k h1 h3 h4 h5 => by
      rw [← hL3, List.getElem?_set_ne (Ne.symm h1), hL2k k h1 h3 h4, hL1k k h4 h5]
    have hL3len : L3.length = 35 := by rw [← hL3]; simp [hL2len]
    obtain ⟨L4, R4, hL4len, hL4k⟩ := gmov_sim env { st with mem := M } F ki (closureInfoOf p).shiftValue.toNat
      (p.pileFlute.get ⟨pile, hpile⟩).toNat toPile.toNat L3 hfl1 (UInt8.toNat_lt _) (by omega) hsv16 hL3len
      (by rw [← hL3]; simp [hL2len]) (by rw [hL3k 2 (by decide) (by decide) (by decide) (by decide), hl2])
      (by rw [← hL3, List.getElem?_set_ne (by decide), hL2k 5 (by decide) (by decide) (by decide), ← hL1]; simp [hlen])
      (by rw [hL3k 26 (by decide) (by decide) (by decide) (by decide), hl26]) hki htab (by simp only; omega)
      (by omega) hsz
    obtain ⟨mv', hmv', hmvv⟩ := getMovable_eq ki (closureInfoOf p).shiftValue (p.pileFlute.get ⟨pile, hpile⟩) toPile g₁
      hfl1 htp14 hsv16
    rw [← hfin] at hmv'
    have hmve : mv = mv' := (EStateM.Result.ok.inj (hmv.symm.trans hmv')).1
    subst hmve
    rw [← hmvv] at R4
    -- the common prefix, up to `pTest`
    have hpre : ∀ rest r0, Runs env (pTest ++ rest) ⟨{ st with mem := M }, L4, [.i32 (BitVec.ofNat 32 mv.toNat)]⟩ r0 →
        Runs env (pDepth ++ ([.block (.val .i32) pDestBody] ++ (pDestSet ++ ([.block (.val .i32) pMovBody] ++
          (pTest ++ rest))))) ⟨{ st with mem := M }, ls, []⟩ r0 := by
      intro rest r0 h
      refine depth_pos_sim env _ P pile p ls hpile hd _ _ hlen hl12 hl27 hl32 hpos (by simp only; omega) hsz ?_
      rw [hL1]
      refine Runs.append R2 ?_
      simp only [pDestSet, List.cons_append, List.nil_append]
      kstep [hL2len]
      rw [hL3]
      exact Runs.append R4 h
    have hl9' : L4[9]? = some (.i32 (BitVec.ofNat 32 w.toNat)) := by
      rw [hL4k 9 (by decide), hL3k 9 (by decide) (by decide) (by decide) (by decide), hl9]
    rcases hrest with ⟨hz, rfl, hg⟩ | ⟨hnz, fk, child, cs, hmove, hcanc, hdsc, hrec, hidx, rfl⟩
    · -- cannot move: leave the iteration
      subst hg
      refine ⟨⟨g₂.hashmap, rfl⟩, M, L4.set 34 (.i32 (BitVec.ofNat 32 mv.toNat)), ?_, by simp [hL4len],
        by simpa [List.getElem?_set] using hl9', rfl, hhm, fun _ _ => rfl⟩
      apply Runs.block_head (np := 0) (nr := 0) (by rfl) (sig := .br 0)
      · simp only [pIter, List.append_assoc]
        exact hpre _ _ (test_skip env _ mv w L4 _ hL4len hl9' hz)
      · simp only [afterBlock, iterSig, List.take_zero, List.drop_zero, List.append_nil]
        exact Runs.nil _
    · -- the move
      have hb5 : (p.pileDepth.get ⟨pile, hpile⟩).toNat - 1 < 5 := by omega
      obtain ⟨-, fk1, p1, hrf, hmerged1, hdr⟩ := move_split g₁ p child (UInt32.ofNat pile) toPile fk hpu hwf hcan
        (by rw [hfin]; exact hd) (by rw [hfin]; exact hb5) hgd hmove
      generalize hL5 : L4.set 34 (.i32 (BitVec.ofNat 32 mv.toNat)) = L5
      have hL5k : ∀ k, k ≠ 1 → k ≠ 3 → k ≠ 4 → k ≠ 5 → k ≠ 34 → L5[k]? = ls[k]? := fun k h1 h3 h4 h5 h34 => by
        rw [← hL5, List.getElem?_set_ne (Ne.symm h34), hL4k k h4, hL3k k h1 h3 h4 h5]
      have hL5len : L5.length = 35 := by rw [← hL5]; simp [hL4len]
      -- the child struct: a copy of the parent
      obtain ⟨M1, R5, hM1s, hM1c, hM1f⟩ := copy_sim env { st with mem := M } P F pile L5 hL5len
        (by rw [hL5k 0 (by decide) (by decide) (by decide) (by decide) (by decide), hl0])
        (by rw [hL5k 2 (by decide) (by decide) (by decide) (by decide) (by decide), hl2])
        (by rw [hL5k 12 (by decide) (by decide) (by decide) (by decide) (by decide), hl12])
        (by rw [hL5k 20 (by decide) (by decide) (by decide) (by decide) (by decide), hl20])
        hpile hFP (by omega) (by simp only; omega) hsz
      simp only at hM1s hM1c hM1f
      have hposF : PosAt M1 F p := PosAt.copy hpos hM1c
      have hflm : (M.get! (P + 14 + pile)).toNat = (p.pileFlute.get ⟨(UInt32.ofNat pile).toNat, hpu⟩).toNat := by
        have := hpos.pileFlute pile hpile; simp only [u8, readLE_one] at this; rw [this, hfin]; rfl
      rw [hflm] at R5
      generalize hL6 : L5.set 3 (.i32 (BitVec.ofNat 32 (p.pileFlute.get ⟨(UInt32.ofNat pile).toNat, hpu⟩).toNat)) = L6 at R5
      have hL6len : L6.length = 35 := by rw [← hL6]; simp [hL5len]
      have hL6k : ∀ k, k ≠ 1 → k ≠ 3 → k ≠ 4 → k ≠ 5 → k ≠ 34 → L6[k]? = ls[k]? := fun k h1 h3 h4 h5 h34 => by
        rw [← hL6, List.getElem?_set_ne (Ne.symm h3), hL5k k h1 h3 h4 h5 h34]
      have hL6_1 : L6[1]? = some (.i32 (BitVec.ofNat 32 toPile.toNat)) := by
        rw [← hL6, List.getElem?_set_ne (by decide), ← hL5, List.getElem?_set_ne (by decide), hL4k 1 (by decide),
          ← hL3]; simp [hL2len]
      obtain ⟨M2, L7, R7, hM2s, hposF2, hM2f, hL7len, hL7k⟩ := destupd_sim env { st with mem := M1 } F
        (UInt32.ofNat pile) toPile p L6 hpu htp14 hL6len hL6_1
        (by rw [hL6k 2 (by decide) (by decide) (by decide) (by decide) (by decide), hl2])
        (by rw [← hL6]; simp [hL5len])
        (by rw [hL6k 20 (by decide) (by decide) (by decide) (by decide) (by decide), hl20])
        (by rw [hL6k 33 (by decide) (by decide) (by decide) (by decide) (by decide), hl33])
        hposF (by simp only; omega) (by omega) (by simp only; omega)
      simp only at hM2s hM2f
      -- `removeFlute` through func 2
      have hdq : (SolverSpec.moveDestPre (UInt32.ofNat pile) toPile hpu p).pileDepth = p.pileDepth :=
        SolverSpec.moveDestPre_pileDepth _ _ _ _
      have hM2lay : LayoutAt M2 g₁ := MidSim.LayoutAt.congr hlay (by omega) (fun a ha => by
        rw [hM2f a (Or.inl (by omega)), hM1f a (Or.inl (by omega))])
      have hM2tab : TablesAt M2 := MidSim.TablesAt.congr htab (fun a ha => by
        rw [hM2f a (Or.inl (by omega)), hM1f a (Or.inl (by omega))])
      obtain ⟨fk1', p1', M3, hrf', R8, hposF3, hM3s, hM3f⟩ := remove_sim env himp hfun2 hty2 { st with mem := M2 } g₁ F
        (UInt32.ofNat pile) (SolverSpec.moveDestPre (UInt32.ofNat pile) toPile hpu p) L7 hpu
        (by rw [hdq, hfin]; omega) (by rw [hdq, hfin]; omega) hwf.card2pile_lt hreal hM2lay hM2tab hposF2 hL7len
        (by rw [hL7k 2 (by decide), hL6k 2 (by decide) (by decide) (by decide) (by decide) (by decide), hl2])
        (by rw [hL7k 12 (by decide), hL6k 12 (by decide) (by decide) (by decide) (by decide) (by decide), hl12,
          ofNat_pile_toNat hpile])
        (by rw [hL7k 17 (by decide), hL6k 17 (by decide) (by decide) (by decide) (by decide) (by decide), hl17])
        (by simp only; omega) (by omega) (by simp only; omega)
      simp only at hM3s hM3f
      have hrfe := hrf.symm.trans hrf'
      simp only [EStateM.Result.ok.injEq, Prod.mk.injEq, true_and] at hrfe
      obtain ⟨rfl, rfl⟩ := hrfe
      -- the drain
      generalize hL8 : ((L7.set 4 (.i32 (BitVec.ofNat 32 (F + 4 + (UInt32.ofNat pile).toNat)))).set 21
        (.i32 (BitVec.ofNat 32 fk1.toNat))).set 1 (.i32 (BitVec.ofNat 32 p1.busyAces.toNat)) = L8 at R8
      have hL8len : L8.length = 35 := by rw [← hL8]; simp [hL7len]
      have hL8k : ∀ k, k ≠ 1 → k ≠ 3 → k ≠ 4 → k ≠ 5 → k ≠ 21 → k ≠ 34 → L8[k]? = ls[k]? :=
        fun k h1 h3 h4 h5 h21 h34 => by
          rw [← hL8, List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h21),
            List.getElem?_set_ne (Ne.symm h4), hL7k k h4, hL6k k h1 h3 h4 h5 h34]
      have hM3lay : LayoutAt M3 g₁ := MidSim.LayoutAt.congr hM2lay (by omega) (fun a ha => hM3f a (Or.inl (by omega)))
      have hM3tab : TablesAt M3 := MidSim.TablesAt.congr hM2tab (fun a ha => hM3f a (Or.inl (by omega)))
      obtain ⟨M4, L9, R9, hL9_21, -, hmergedc, hM4s, hM4f, hposF4⟩ := hdrain env { st with mem := M } g₁ F p1 fk1
        M3 L8 fk (g₁, child) hwf (by omega) hsz hwf.card2pile_lt hreal hmerged1 (by simp only; omega)
        (by omega) hM3lay hM3tab hposF3 hL8len (by rw [← hL8]; simp [hL7len]) 
        (by rw [hL8k 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl2])
        (by rw [hL8k 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl17])
        (by rw [hL8k 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl20])
        (by rw [← hL8]; simp [hL7len])
        (by rw [hL8k 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl28])
        (by rw [hL8k 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl29]) hdr
      simp only at hposF4
      have hfr9 : ∀ k, Wasm.writesL [.if_ .empty pDrainBody []] k = false → L9[k]? = L8[k]? :=
        fun k hk => (Runs.locals_frame env R9 k hk).1
      have hM4f' : ∀ a, a < F ∨ F + 36 ≤ a → M4.get! a = M.get! a := fun a ha => by
        rw [hM4f a ha, hM3f a ha, hM2f a ha, hM1f a ha]
      -- the recursive call, from the contract at the smaller bound
      obtain ⟨mem5, hcall, hs5, hhm5, hf5⟩ := hIH g₁ child cs g₂ { st with mem := M4 } F F (by omega) hwf hcanc
        hreal hrec hSPg hF le_rfl (by unfold stackTop; omega) (by unfold stackTop; simp only; omega)
        (by simp only; omega)
        (MidSim.LayoutAt.congr hM3lay (by omega) (fun a ha => hM4f a (Or.inl (by omega))))
        (MidSim.TablesAt.congr hM3tab (fun a ha => hM4f a (Or.inl (by omega))))
        (HashAt.congr6 hhm (fun a h1 h2 => hM4f' a (Or.inl (by omega)))) hposF4
      simp only at hs5 hf5
      have hfpc : child.freePiles.toNat < 11 := by
        have h := freePiles_bound hcanc.toSolverInvMerged
        have : child.freePiles.toInt = (child.freePiles.toNat : Int) := rfl
        omega
      have hci := closureInfos_eq hfpc
      have hshc : (closureInfoOf child).shiftValue.toNat < 16 := by
        unfold closureInfoOf
        have hh : ∀ f : Fin 11, (closureInfos.get f).shiftValue.toNat < 16 := by decide
        exact hh _
      have hidx' : (closureInfos[child.freePiles.toNat]).offset.toNat +
          (cs.toNat &&& (fk.toNat >>> (closureInfos[child.freePiles.toNat]).shiftValue.toNat)) < 100 := by
        rw [hci]
        have : (cs &&& fk >>> (closureInfoOf child).shiftValue.toUInt16).toNat =
            cs.toNat &&& (fk.toNat >>> (closureInfoOf child).shiftValue.toNat) := by
          simp [UInt16.toNat_and, UInt16.toNat_shiftRight, Nat.mod_eq_of_lt hshc]
        rw [← this]; exact hidx
      have hL9len : L9.length = 35 := by rw [(Runs.locals_frame env R9 0 (by decide)).2, hL8len]
      have hmv256 : mv.toNat < 256 := by rw [hmvv]; exact movableVal_lt _ _ _ _
      have hmv34 : L9[34]? = some (.i32 (BitVec.ofNat 32 mv.toNat)) := by
        rw [hfr9 34 (by decide), ← hL8, List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
          List.getElem?_set_ne (by decide), hL7k 34 (by decide), ← hL6, List.getElem?_set_ne (by decide), ← hL5]
        simp [hL4len]
      have g9 : ∀ k, Wasm.writesL [.if_ .empty pDrainBody []] k = false → k ≠ 1 → k ≠ 3 → k ≠ 4 → k ≠ 5 →
          k ≠ 21 → k ≠ 34 → L9[k]? = ls[k]? := fun k hw h1 h3 h4 h5 h21 h34 => by
        rw [hfr9 k hw, hL8k k h1 h3 h4 h5 h21 h34]
      have htab5 : TablesAt mem5 := TablesAt.congr6 (MidSim.TablesAt.congr hM3tab
        (fun a ha => hM4f a (Or.inl (by omega)))) (fun a ha => hf5 a (by
          simp only [F6Writable, hashmapAddr, hitAddr, missAddr, BIG_HASH_SIZE]; omega))
      obtain ⟨L10, R10, hL10len, hL10k, hL10_9⟩ := rec_sim env himp hfun6 hty0 st M4 mem5 F child.freePiles.toNat
        w.toNat comp.toNat mv.toNat fk.toNat cs.toNat (closureInfoOf p).shiftValue.toNat allk.toNat child L9 rfl hfpc
        w.toNat_lt hcomp hmv256 fk.toNat_lt cs.toNat_lt hsv16 hallk hidx' hL9len
        (by rw [g9 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl2])
        (by rw [g9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl9])
        (by rw [g9 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl15])
        (by rw [g9 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl16])
        hL9_21
        (by rw [g9 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl26])
        hmv34 hposF4 (MidSim.TablesAt.congr hM3tab (fun a ha => hM4f a (Or.inl (by omega)))) (by omega) (by omega)
        (by omega) htab5 (by omega) (by omega) hcall
      -- the Lean value of the new `solvable`
      have hsol := sol_bridge w comp mv fk cs (closureInfoOf child).shiftValue (closureInfoOf p).shiftValue
        (closureInfoOf child).offset hshc hsv16 hidx
      rw [hci, ← hsol] at R10 hL10_9
      refine ⟨recCheck_frame (SolverSpec.DepthSum child + 1) g₁ g₂ child cs (by omega) hwf hcanc hrec, mem5, L10, ?_, hL10len, ?_, by omega, hhm5, fun a ha => ?_⟩
      · rw [List.append_assoc] at R8
        rw [List.append_assoc] at R10
        rw [← hL5] at R5
        have hbody := hpre _ _ (test_pass env _ mv w L4 _ _ hL4len hl9' (by simpa using hnz)
          (Runs.append R5 (Runs.append R7 (Runs.append R8 (Runs.append R9 R10)))))
        apply Runs.block_head (np := 0) (nr := 0) (by rfl) (by simp only [pIter, List.append_assoc]; exact hbody)
        simp only [List.drop_zero]
        exact after_iter _ _ _ _
      · rw [value_ite]; exact hL10_9
      · rw [hf5 a (fun h => ha (Or.inl h)), hM4f' a (by
          by_contra hc; exact ha (Or.inr (by omega)))]

end Wasm.Func6Iter
