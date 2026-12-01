import Seahaven.WebassemblyProof.DrainSim
import Seahaven.Webassembly.MoveSim
import Seahaven.SolverSpecMove

/-!
# `move` refines `Solver.move`

`move p pile toPile` is the destination update (`moveDestPre`), `removeFlute`, and the drain
(`SolverSpecMove.moveDest_run_eq`).  Stated like `move_merged`: from a canonical position and a
valid move, the Lean run exists, its result is canonical with a smaller `DepthSum`, and the wasm
call computes it.
-/

namespace Seahaven.WebassemblyProof.MoveProof

open Wasm Solver SolverSpec Seahaven.Webassembly Layout Code Asm CleanupPileSim MoveAcesSim
  DrainSim

/-- The locals of `move`: `p pile tgt fl`. -/
def mvl (P pile tgt fl : Nat) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile), .i32 (BitVec.ofNat 32 tgt),
   .i32 (BitVec.ofNat 32 fl)]

/-- The destination update leaves `moveDestPre` in the position. -/
theorem moveDest_runs {σ} (env : Env σ) (st : Store σ) (game : PosType) (P : Nat) (pile : UInt32)
    (tgt : UInt8) (hpile : pile.toNat < 10) (hto : tgt.toNat ≤ 14) (hs : st.mem.size = 2162688)
    (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hpos : PosAt st.mem P game) :
    ∃ M', Outside P st.mem M' ∧ PosAt M' P (moveDestPre pile tgt hpile game) ∧
      Runs env moveDest ⟨st, mvl P pile.toNat tgt.toNat 0, []⟩
        (.normal, ⟨{ st with mem := M' }, mvl P pile.toNat tgt.toNat
          (game.pileFlute[pile.toNat]'hpile).toNat, []⟩) := by
  have hfl : st.mem.get! (P + pile.toNat + 14) = game.pileFlute[pile.toNat]'hpile := by
    rw [show P + pile.toNat + 14 = P + 14 + pile.toNat by omega]; exact hpos.get_pileFlute hpile
  have hto256 := tgt.toNat_lt
  by_cases h10 : tgt.toNat < 10
  · have hft : st.mem.get! (P + tgt.toNat + 14) = game.pileFlute[tgt.toNat]'h10 := by
      rw [show P + tgt.toNat + 14 = P + 14 + tgt.toNat by omega]; exact hpos.get_pileFlute h10
    refine ⟨st.mem.set! (P + 14 + tgt.toNat) (game.pileFlute[tgt.toNat]'h10 +
      game.pileFlute[pile.toNat]'hpile), Outside.set (Outside.refl _ _) _ ⟨by omega, by omega⟩, ?_, ?_⟩
    · simp only [moveDestPre, h10, dif_pos]
      exact PosAt.set_pileFlute hpos h10 _ (by omega)
    · simp only [moveDest, mvl, asm]
      iterate 5 hstep [hfl]
      iterate 3 hstep
      simp only [h10, decide_true, if_true]
      refine Runs.if_head_then (np := 0) (nr := 0) (sig := .normal) (s := [])
        (c1 := ⟨{ st with mem := st.mem.set! (P + 14 + tgt.toNat) (game.pileFlute[tgt.toNat]'h10 +
          game.pileFlute[pile.toNat]'hpile) }, mvl P pile.toNat tgt.toNat
          (game.pileFlute[pile.toNat]'hpile).toNat, []⟩) rfl rfl (by decide) ?_ (Runs.nil _)
      simp only [mvl]
      iterate 10 hstep [hft, show P + tgt.toNat + 14 = P + 14 + tgt.toNat by omega, UInt8.ofNat_toNat,
        hpos.get_pileFlute h10]
      exact Runs.nil _
  · have hu : st.mem.get! (P + 32) = game.usedSpace := hpos.get_usedSpace
    by_cases h14 : tgt.toNat < 14
    · have hk : st.mem.get! (P + (tgt.toNat - 10) + 28) = game.kings[tgt.toNat - 10]'(by omega) := by
        rw [show P + (tgt.toNat - 10) + 28 = P + 28 + (tgt.toNat - 10) by omega]
        exact hpos.get_kings (by omega)
      let M1 := st.mem.set! (P + 28 + (tgt.toNat - 10))
        (game.kings[tgt.toNat - 10]'(by omega) - game.pileFlute[pile.toNat]'hpile)
      let M2 := M1.set! (P + 32) (game.usedSpace + game.pileFlute[pile.toNat]'hpile)
      have hM1 : M1.size = 2162688 := by simp [M1, hs]
      have hu1 : M1.get! (P + 32) = game.usedSpace := by
        simp only [M1]; rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), hu]
      refine ⟨M2, (Outside.set (Outside.set (Outside.refl _ _) _ ⟨by omega, by omega⟩) _
        ⟨by omega, by omega⟩), ?_, ?_⟩
      · simp only [moveDestPre, h10, h14, dif_neg, dif_pos, not_false_eq_true, M2, M1]
        exact PosAt.set_usedSpace (PosAt.set_kings hpos (by omega) _ (by omega)) _ (by simp; omega)
      · simp only [moveDest, mvl, asm]
        iterate 5 hstep [hfl]
        iterate 3 hstep
        simp only [h10, decide_false, Bool.false_eq_true, if_false]
        refine Runs.if_head_else (np := 0) (nr := 0) (sig := .normal) (s := [])
          (c1 := ⟨{ st with mem := M2 }, mvl P pile.toNat tgt.toNat
            (game.pileFlute[pile.toNat]'hpile).toNat, []⟩) rfl rfl ?_ (Runs.nil _)
        simp only [mvl]
        iterate 3 hstep
        simp only [h14, decide_true, if_true]
        refine Runs.if_then (c1 := ⟨{ st with mem := M1 }, mvl P pile.toNat tgt.toNat
            (game.pileFlute[pile.toNat]'hpile).toNat, []⟩) rfl (by decide) ?_ ?_
        · simp only [mvl]
          have hk' := hpos.get_kings (i := tgt.toNat - 10) (by omega)
          iterate 14 hstep [hk, hk', UInt8.ofNat_toNat,
            show P + (tgt.toNat - 10) + 28 = P + 28 + (tgt.toNat - 10) by omega]
          exact Runs.nil _
        · simp only [mvl, List.append_nil]
          iterate 6 hstep [hu1, UInt8.ofNat_toNat]
          exact Runs.nil _
    · let M2 := st.mem.set! (P + 32) (game.usedSpace + game.pileFlute[pile.toNat]'hpile)
      refine ⟨M2, Outside.set (Outside.refl _ _) _ ⟨by omega, by omega⟩, ?_, ?_⟩
      · simp only [moveDestPre, h10, h14, dif_neg, not_false_eq_true, M2]
        exact PosAt.set_usedSpace hpos _ (by omega)
      · simp only [moveDest, mvl, asm]
        iterate 5 hstep [hfl]
        iterate 3 hstep
        simp only [h10, decide_false, Bool.false_eq_true, if_false]
        refine Runs.if_head_else (np := 0) (nr := 0) (sig := .normal) (s := [])
          (c1 := ⟨{ st with mem := M2 }, mvl P pile.toNat tgt.toNat
            (game.pileFlute[pile.toNat]'hpile).toNat, []⟩) rfl rfl ?_ (Runs.nil _)
        simp only [mvl]
        iterate 3 hstep
        simp only [h14, decide_false, Bool.false_eq_true, if_false]
        refine Runs.if_else (c1 := ⟨{ st with mem := st.mem }, mvl P pile.toNat tgt.toNat
            (game.pileFlute[pile.toNat]'hpile).toNat, []⟩) rfl (Runs.nil _) ?_
        simp only [mvl, List.append_nil]
        iterate 6 hstep [hu, UInt8.ofNat_toNat]
        exact Runs.nil _

theorem move_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fMove - env.module.imports.length]? = some Code.move.toFunc := by
  rw [hmod]; rfl

theorem move_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.move.toFunc.typeIdx]? = some ⟨[.i32, .i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem move_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fMove = some ⟨[.i32, .i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem drain_ftype' {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fDrain = some ⟨[.i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

/-- **`move` refines `Solver.move`**: from a canonical position and a valid move (the
hypotheses of `move_merged`), the Lean run exists, its result is canonical with a smaller
`DepthSum`, and the wasm call returns the same forced-kings word and leaves the result in the
position. -/
theorem move_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (game : PosType) (P : Nat) (pile : UInt32) (tgt : UInt8)
    (hwf : WellFormedLayout g) (hcanon : IsCanonicalPos g game)
    (hvalid : MoveValid g game pile tgt) (hpile : pile.toNat < 10)
    (hidx5 : (game.pileDepth.get ⟨pile.toNat, hpile⟩).toNat - 1 < 5) (B : UInt8)
    (hBdef : (g.pos2card.get ⟨pile.toNat, hpile⟩).get
      ⟨(game.pileDepth.get ⟨pile.toNat, hpile⟩).toNat - 1, hidx5⟩ = B)
    (hdv : DestValid g game B tgt)
    (hg : LayoutAt st.mem g) (htab : TablesAt st.mem) (hpos : PosAt st.mem P game)
    (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes) :
    ∃ fk game' mem', EStateM.run (Solver.move pile tgt) (g, game) = .ok fk (g, game') ∧
      IsCanonicalPos g game' ∧ DepthSum game' < DepthSum game ∧
      Calls env fMove [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat),
        .i32 (BitVec.ofNat 32 tgt.toNat)] st ([.i32 (BitVec.ofNat 32 fk.toNat)], { st with mem := mem' }) ∧
      PosAt mem' P game' ∧ Outside P st.mem mem' := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 36 ≤ 2162688 := hPs
  have hs : st.mem.size = 2162688 := hg.size
  obtain ⟨-, hto14, hd0⟩ := hvalid
  have hd1 : 1 ≤ (game.pileDepth.get ⟨pile.toNat, hpile⟩).toNat := by
    have heq : (⟨pile.toNat % 10, by omega⟩ : Fin 10) = ⟨pile.toNat, hpile⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hpile)
    rw [heq] at hd0; exact hd0
  have hmerged := hcanon.toSolverInvMerged
  have hd5 := (hmerged.pileBase ⟨pile.toNat, hpile⟩).pileDepth_bound
  obtain ⟨fk, game', hrun, hcanon', hlt⟩ :=
    move_merged g game pile tgt hwf hcanon ⟨hpile, hto14, hd0⟩ hpile hidx5 B hBdef hdv
  -- the Lean side: removeFlute, then the drain
  have hready := moveDest_cleanupReady g game pile tgt hpile hwf hmerged hd1 B hidx5 hBdef hdv
  obtain ⟨fk1, p1, hrun1, hmerged1, -, -⟩ :=
    removeFlute_merged pile g (moveDestPre pile tgt hpile game) hpile hwf hready
  have hrun' := hrun
  rw [moveDest_run_eq pile tgt g game hpile hto14] at hrun'
  have hrun1' : Solver.removeFlute pile (g, moveDestPre pile tgt hpile game) = .ok fk1 (g, p1) := hrun1
  simp only [EStateM.run, bind, EStateM.bind, hrun1'] at hrun'
  generalize hW : Lean.Loop.forIn Lean.Loop.mk fk1 drainBody (g, p1) = W at hrun'
  cases W with
  | error e s => simp at hrun'
  | ok fk2 s2 =>
  simp only [pure, EStateM.pure] at hrun'
  injection hrun' with hfk hs2
  subst hfk hs2
  -- the wasm side
  obtain ⟨M1, hO1, hpos1, hdest⟩ := moveDest_runs env st game P pile tgt hpile hto14 hs hP' hPs' hpos
  have hqd := moveDestPre_pileDepth pile tgt hpile game
  obtain ⟨fkR, pR, memR, hrunR, hcallR, hposR, hOR⟩ := removeFlute_sim env hmod
    { st with mem := M1 } g _ P pile (hg.outside hP hO1) (htab.outside hP hO1) hpos1
    (realCards_of_wf hwf) (pileIdx_of_wf hwf) hP hPs hpile
    (by simp only [hqd]; exact hd1) (by simp only [hqd]; exact Nat.le_succ_of_le hd5)
  have hRR : Solver.removeFlute pile (g, moveDestPre pile tgt hpile game) = .ok fkR (g, pR) := hrunR
  rw [hrun1'] at hRR
  injection hRR with h1 h2
  injection h2 with _h2a h3
  subst h1 h3
  have hOR' : Outside P st.mem memR := hO1.trans hOR
  obtain ⟨memD, hgD, -, -, hcallD, hposD, hOD⟩ := drain_sim env hmod { st with mem := memR } g p1 P hwf
    (hg.outside hP hOR') (htab.outside hP hOR') hposR hmerged1 hP hPs fk1 hW
  refine ⟨_, _, memD, hrun, hcanon', hlt, ?_, hposD, hOR'.trans hOD⟩
  have hl : Code.move.toFunc.locals.map ValType.default = [.i32 (BitVec.ofNat 32 0)] := rfl
  have hb : Code.move.toFunc.body = moveDest ++
      [.local_get 0, .local_get 0, .local_get 1, .call fRemoveFlute, .call fDrain] := rfl
  have hbody : Runs env Code.move.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat),
        .i32 (BitVec.ofNat 32 tgt.toNat)] ++ Code.move.toFunc.locals.map ValType.default, []⟩
      (.normal, ⟨{ st with mem := memD }, mvl P pile.toNat tgt.toNat
        (game.pileFlute[pile.toNat]'hpile).toNat, [.i32 (BitVec.ofNat 32 fk2.toNat)]⟩) := by
    rw [hl, hb]
    refine Runs.append hdest ?_
    simp only [mvl]
    iterate 3 hstep
    refine Runs.cons (RunsI.call (removeFlute_ftype hmod) hcallR) ?_
    simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.length_cons, List.length_nil]
    refine Runs.cons (RunsI.call (drain_ftype' hmod) hcallD) ?_
    exact Runs.nil _
  exact Calls.func (by rw [hmod]; decide) (move_func hmod) (move_type hmod) hbody

end Seahaven.WebassemblyProof.MoveProof
