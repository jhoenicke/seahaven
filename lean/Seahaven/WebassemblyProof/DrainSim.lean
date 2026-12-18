import Seahaven.Webassembly.MoveAcesSim
import Seahaven.SolverSpecDrain

/-!
# `drain` refines the Lean drain loop

`drain p fk` is `while busyAces ≠ 0 do fk := fk &&& moveAces p`, the loop that ends both
`move` and `convertFromPilesKings` (`SolverRealSpec.drainBody`).  The Lean loop's run is
given (inversion style); the induction measure is `drank`, which `moveAces_merged` shows to
drop with each step.  This file needs the mathlib-based invariant files and is built from
the `lean/` package.
-/

namespace Seahaven.WebassemblyProof.DrainSim

open Wasm Solver SolverSpec Seahaven.Webassembly Layout Code Asm CleanupPileSim MoveAcesSim

/-! ## The deal invariants from `WellFormedLayout` -/

theorem realCards_of_wf {g : Globals} (hwf : WellFormedLayout g) : RealCards g := by
  intro q dd hq hd
  have h := hwf.pos2card_real ⟨q, hq⟩ ⟨dd, hd⟩
  have e : (g.pos2card.get ⟨q, hq⟩).get ⟨dd, hd⟩ = (g.pos2card[q]'hq)[dd]'hd := rfl
  rw [e] at h
  obtain ⟨h1, h2, -⟩ := h
  rw [SUIT_toNat] at h1
  rw [VALUE_toNat] at h2
  constructor <;> omega

theorem pileIdx_of_wf {g : Globals} (hwf : WellFormedLayout g) : PileIdx g := hwf.card2pile_lt

theorem depthsLe5_of_wf {g : Globals} (hwf : WellFormedLayout g) : DepthsLe5 g := by
  intro i hi h1 h13
  have hreal : IsRealCard (UInt8.ofNat i) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [SUIT_toNat, VALUE_toNat, UInt8.toNat_ofNat'] <;> omega
  have := hwf.depth_le _ hreal
  simp only [cardDepth, UInt8.toNat_ofNat', show i % 2 ^ 8 = i by omega, hi, dif_pos] at this
  exact this

/-! ## The measure -/

def drank (game : PosType) : Nat :=
  ((13 - (VALUE (game.aces.get (0 : Fin 4))).toNat) +
    (13 - (VALUE (game.aces.get (1 : Fin 4))).toNat) +
    (13 - (VALUE (game.aces.get (2 : Fin 4))).toNat) +
    (13 - (VALUE (game.aces.get (3 : Fin 4))).toNat)) * 16 + game.busyAces.toNat

/-- **`rank` strictly decreases across one `moveAces_merged` step.**  Uses
    exactly the dichotomy exposed by `moveAces_merged`'s strengthened
    conclusion: either the processed suit's own ace strictly advances (so the
    sum term drops by `≥ 1`, swamping any change to the `< 16` remainder), or
    the aces are entirely unchanged and `busyAces.toNat` itself strictly
    drops. -/
theorem drank_decrease (g : Globals) (game game1 : PosType)
    (hmerged : SolverInvMerged g game) (hmerged1 : SolverInvMerged g game1)
    (hbusy : game.busyAces ≠ 0)
    (hframe1 : ∀ s : Fin 4, s.val ≠ ctz game.busyAces → game1.aces.get s = game.aces.get s)
    (hdich1 : ∀ s : Fin 4, s.val = ctz game.busyAces →
      (VALUE (game1.aces.get s)).toNat > (VALUE (game.aces.get s)).toNat ∨
      (game1.aces = game.aces ∧ game1.busyAces.toNat < game.busyAces.toNat)) :
    drank game1 < drank game := by
  have hsuit4 : ctz game.busyAces < 4 := ctz_lt_four hmerged.busyAces_lt16 hbusy
  have hb0 : (VALUE (game.aces.get (0 : Fin 4))).toNat ≤ 13 :=
    (hmerged.aces_kings_valid 0).2.1
  have hb1 : (VALUE (game.aces.get (1 : Fin 4))).toNat ≤ 13 :=
    (hmerged.aces_kings_valid 1).2.1
  have hb2 : (VALUE (game.aces.get (2 : Fin 4))).toNat ≤ 13 :=
    (hmerged.aces_kings_valid 2).2.1
  have hb3 : (VALUE (game.aces.get (3 : Fin 4))).toNat ≤ 13 :=
    (hmerged.aces_kings_valid 3).2.1
  have hb0' : (VALUE (game1.aces.get (0 : Fin 4))).toNat ≤ 13 :=
    (hmerged1.aces_kings_valid 0).2.1
  have hb1' : (VALUE (game1.aces.get (1 : Fin 4))).toNat ≤ 13 :=
    (hmerged1.aces_kings_valid 1).2.1
  have hb2' : (VALUE (game1.aces.get (2 : Fin 4))).toNat ≤ 13 :=
    (hmerged1.aces_kings_valid 2).2.1
  have hb3' : (VALUE (game1.aces.get (3 : Fin 4))).toNat ≤ 13 :=
    (hmerged1.aces_kings_valid 3).2.1
  have hbz16 : game1.busyAces.toNat < 16 := by
    have := hmerged1.busyAces_lt16
    rwa [UInt8.lt_iff_toNat_lt, show ((16 : UInt8).toNat = 16) from by decide] at this
  have hcase : ctz game.busyAces = 0 ∨ ctz game.busyAces = 1 ∨ ctz game.busyAces = 2 ∨
      ctz game.busyAces = 3 := by omega
  unfold drank
  rcases hcase with h | h | h | h
  · have hf1 : game1.aces.get (1 : Fin 4) = game.aces.get (1 : Fin 4) := hframe1 1 (by omega)
    have hf2 : game1.aces.get (2 : Fin 4) = game.aces.get (2 : Fin 4) := hframe1 2 (by omega)
    have hf3 : game1.aces.get (3 : Fin 4) = game.aces.get (3 : Fin 4) := hframe1 3 (by omega)
    rw [hf1, hf2, hf3]
    rcases hdich1 0 (by omega) with hv | ⟨haeq, hbdec⟩
    · omega
    · have hf0 : game1.aces.get (0 : Fin 4) = game.aces.get (0 : Fin 4) := by
        rw [haeq]
      rw [hf0]; omega
  · have hf0 : game1.aces.get (0 : Fin 4) = game.aces.get (0 : Fin 4) := hframe1 0 (by omega)
    have hf2 : game1.aces.get (2 : Fin 4) = game.aces.get (2 : Fin 4) := hframe1 2 (by omega)
    have hf3 : game1.aces.get (3 : Fin 4) = game.aces.get (3 : Fin 4) := hframe1 3 (by omega)
    rw [hf0, hf2, hf3]
    rcases hdich1 1 (by omega) with hv | ⟨haeq, hbdec⟩
    · omega
    · have hf1 : game1.aces.get (1 : Fin 4) = game.aces.get (1 : Fin 4) := by
        rw [haeq]
      rw [hf1]; omega
  · have hf0 : game1.aces.get (0 : Fin 4) = game.aces.get (0 : Fin 4) := hframe1 0 (by omega)
    have hf1 : game1.aces.get (1 : Fin 4) = game.aces.get (1 : Fin 4) := hframe1 1 (by omega)
    have hf3 : game1.aces.get (3 : Fin 4) = game.aces.get (3 : Fin 4) := hframe1 3 (by omega)
    rw [hf0, hf1, hf3]
    rcases hdich1 2 (by omega) with hv | ⟨haeq, hbdec⟩
    · omega
    · have hf2 : game1.aces.get (2 : Fin 4) = game.aces.get (2 : Fin 4) := by
        rw [haeq]
      rw [hf2]; omega
  · have hf0 : game1.aces.get (0 : Fin 4) = game.aces.get (0 : Fin 4) := hframe1 0 (by omega)
    have hf1 : game1.aces.get (1 : Fin 4) = game.aces.get (1 : Fin 4) := hframe1 1 (by omega)
    have hf2 : game1.aces.get (2 : Fin 4) = game.aces.get (2 : Fin 4) := hframe1 2 (by omega)
    rw [hf0, hf1, hf2]
    rcases hdich1 3 (by omega) with hv | ⟨haeq, hbdec⟩
    · omega
    · have hf3 : game1.aces.get (3 : Fin 4) = game.aces.get (3 : Fin 4) := by
        rw [haeq]
      rw [hf3]; omega

/-! ## The wasm loop -/

/-- The locals of `drain`: `p`, the accumulator, and the five of the inlined `moveAces`. -/
def dl (P acc : Nat) (y2 y3 y4 y5 y6 : Val) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 acc), y2, y3, y4, y5, y6]

theorem drain_step {σ} (env : Env σ) (st : Store σ)
    (M M' : ByteArray) (P acc acc' : Nat) (b : UInt8) (y2 y3 y4 y5 y6 z2 z3 z4 z5 z6 : Val)
    (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hb : M.get! (P + 34) = b) (hb0 : b ≠ 0)
    (hma : Runs env maBody ⟨{ st with mem := M }, dl P acc y2 y3 y4 y5 y6, []⟩
      (.normal, ⟨{ st with mem := M' }, dl P acc' z2 z3 z4 z5 z6, []⟩)) :
    Runs env drainLoop ⟨{ st with mem := M }, dl P acc y2 y3 y4 y5 y6, []⟩
      (.br 0, ⟨{ st with mem := M' }, dl P acc' z2 z3 z4 z5 z6, []⟩) := by
  have hb0' : b.toNat ≠ 0 := fun h => hb0 (UInt8.toNat_inj.1 (by rw [h]; rfl))
  simp only [drainLoop, asm, List.cons_append, List.nil_append]
  simp only [dl] at hma ⊢
  iterate 3 hstep
  have hz : (BitVec.ofNat 32 (M.get! (P + 34)).toNat == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := b.toNat_lt; rw [hb]; omega), hb] at this
    exact hb0' this
  simp only [hz, Bool.false_eq_true, if_false]
  refine Runs.br_if_not rfl ?_
  exact Runs.append hma (Runs.br_head _)

theorem drain_exit {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P acc : Nat)
    (y2 y3 y4 y5 y6 : Val) (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hb : M.get! (P + 34) = 0) :
    Runs env drainLoop ⟨{ st with mem := M }, dl P acc y2 y3 y4 y5 y6, []⟩
      (.br 1, ⟨{ st with mem := M }, dl P acc y2 y3 y4 y5 y6, []⟩) := by
  simp only [drainLoop, dl, asm, List.cons_append, List.nil_append]
  iterate 3 hstep
  have hz : (BitVec.ofNat 32 (M.get! (P + 34)).toNat == 0) = true := by
    rw [hb]; rfl
  simp only [hz, if_true]
  exact Runs.br_if_taken rfl (by decide)

theorem merged_bounds {g : Globals} {game : PosType} (hmerged : SolverInvMerged g game) :
    game.busyAces.toNat < 16 ∧
      ∀ i (h : i < 4), (game.aces[i]'h).toNat < 64 ∧ (game.aces[i]'h).toNat % 16 ≤ 13 := by
  refine ⟨?_, fun i hi => ?_⟩
  · have := hmerged.busyAces_lt16; rwa [UInt8.lt_iff_toNat_lt] at this
  · obtain ⟨h1, h2, -⟩ := hmerged.aces_kings_valid ⟨i, hi⟩
    have e : game.aces.get ⟨i, hi⟩ = game.aces[i]'hi := rfl
    rw [e] at h1 h2
    have hs := congrArg UInt8.toNat h1
    rw [SUIT_toNat] at hs
    rw [VALUE_toNat] at h2
    have : (i.toUInt8).toNat = i := by simp; omega
    simp only at hs
    constructor <;> omega

/-- **The drain loop**, by induction on a bound of `drank`. -/
theorem drain_loop {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (P : Nat) (hwf : WellFormedLayout g) (hg0 : LayoutAt st.mem g)
    (htab0 : TablesAt st.mem) (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes) :
    ∀ n (game : PosType) (acc : UInt16) (M : ByteArray) (accF : UInt16) (sF : Globals × PosType)
      (y2 y3 y4 y5 y6 : Val),
      drank game < n → SolverInvMerged g game → Outside P st.mem M → PosAt M P game →
      Lean.Loop.forIn Lean.Loop.mk acc drainBody (g, game) = .ok accF sF →
      ∃ M' z2 z3 z4 z5 z6, sF.1 = g ∧ sF.2.busyAces = 0 ∧ SolverInvMerged g sF.2 ∧
        Outside P st.mem M' ∧ PosAt M' P sF.2 ∧
        RunsI env (.loop .empty drainLoop)
          ⟨{ st with mem := M }, dl P acc.toNat y2 y3 y4 y5 y6, []⟩
          (.br 0, ⟨{ st with mem := M' }, dl P accF.toNat z2 z3 z4 z5 z6, []⟩) := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 36 ≤ 2162688 := hPs
  intro n
  induction n with
  | zero => intro _ _ _ _ _ hn; omega
  | succ n ih =>
    intro game acc M accF sF y2 y3 y4 y5 y6 hn hmerged hO hpos H
    have hlay := hg0.outside hP hO
    have hs : M.size = 2162688 := hlay.size
    by_cases hb0 : game.busyAces = 0
    · -- nothing left to drain
      rw [Lean.Loop.forIn_eq_of_monadTail] at H
      simp only [drainBody, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hb0,
        Bool.false_eq_true, bne_self_eq_false, reduceIte, pure, EStateM.pure] at H
      injection H with hacc hsF
      subst hacc hsF
      exact ⟨M, _, _, _, _, _, rfl, hb0, hmerged, hO, hpos, RunsI.of_eq (RunsI.loop_out (np := 0)
        (nr := 0) (k := 0) rfl (drain_exit env st M P acc.toNat y2 y3 y4 y5 y6 hs hP' hPs'
          (by rw [hpos.get_busyAces, hb0]))) rfl⟩
    · obtain ⟨hb16, haces⟩ := merged_bounds hmerged
      obtain ⟨fk, game1, hrun1, hmerged1, hframe1, hdich1, -⟩ := moveAces_merged g game hwf hmerged hb0
      obtain ⟨M1, z2, z3, z4, z5, z6, -, hma1, hpos1, hO1⟩ := ma_sim env hmod { st with mem := M } g
        game P acc y2 y3 y4 y5 y6 hlay
        (htab0.outside hP hO) hpos (realCards_of_wf hwf) (pileIdx_of_wf hwf) (depthsLe5_of_wf hwf)
        hP hPs hb0 hb16 haces hrun1
      have hrun1' : Solver.moveAces (g, game) = .ok fk (g, game1) := hrun1
      rw [Lean.Loop.forIn_eq_of_monadTail] at H
      simp only [drainBody, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        bne_iff_ne, ne_eq, hb0, not_false_eq_true, reduceIte, hrun1', pure, EStateM.pure] at H
      have hdec : drank game1 < drank game :=
        drank_decrease g game game1 hmerged hmerged1 hb0 hframe1 hdich1
      obtain ⟨M', w2, w3, w4, w5, w6, h1, h2, h3, h4, h5, hrunL⟩ :=
        ih game1 (acc &&& fk) M1 accF sF z2 z3 z4 z5 z6 (by omega) hmerged1 (hO.trans hO1) hpos1 H
      exact ⟨M', w2, w3, w4, w5, w6, h1, h2, h3, h4, h5, RunsI.loop_again (np := 0) (nr := 0) rfl
        (drain_step env st M M1 P acc.toNat (acc &&& fk).toNat game.busyAces y2 y3 y4 y5 y6
          z2 z3 z4 z5 z6 hs hP' hPs' hpos.get_busyAces hb0 hma1) hrunL⟩

theorem drain_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fDrain - env.module.imports.length]? = some Code.drain.toFunc := by
  rw [hmod]; rfl

theorem drain_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.drain.toFunc.typeIdx]? = some ⟨[.i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem drain_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fDrain = some ⟨[.i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

/-- **`drain` refines the Lean drain loop** `Loop.forIn … acc drainBody`. -/
theorem drain_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (game : PosType) (P : Nat) (hwf : WellFormedLayout g) (hg : LayoutAt st.mem g)
    (htab : TablesAt st.mem) (hpos : PosAt st.mem P game) (hmerged : SolverInvMerged g game)
    (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes) (acc : UInt16) {accF : UInt16}
    {sF : Globals × PosType}
    (H : Lean.Loop.forIn Lean.Loop.mk acc drainBody (g, game) = .ok accF sF) :
    ∃ mem', sF.1 = g ∧ sF.2.busyAces = 0 ∧ SolverInvMerged g sF.2 ∧
      Calls env fDrain [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 acc.toNat)] st
        ([.i32 (BitVec.ofNat 32 accF.toNat)], { st with mem := mem' }) ∧
      PosAt mem' P sF.2 ∧ Outside P st.mem mem' := by
  obtain ⟨M', z2, z3, z4, z5, z6, h1, h2, h3, hO, hpos', hrunL⟩ := drain_loop env hmod st g P hwf
    hg htab hP hPs (drank game + 1) game acc st.mem accF sF (.i32 0) (.i32 0) (.i32 0) (.i32 0)
    (.i32 0) (by omega) hmerged (Outside.refl _ _) hpos H
  have hl : Code.drain.toFunc.locals.map ValType.default =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := rfl
  have hb : Code.drain.toFunc.body = [.block .empty [.loop .empty drainLoop], .local_get 1] := rfl
  have hbody : Runs env Code.drain.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 acc.toNat)] ++
        Code.drain.toFunc.locals.map ValType.default, []⟩
      (.normal, ⟨{ st with mem := M' }, dl P accF.toNat z2 z3 z4 z5 z6,
        [.i32 (BitVec.ofNat 32 accF.toNat)]⟩) := by
    rw [hl, hb]
    simp only [dl] at hrunL ⊢
    simp only [List.cons_append, List.nil_append]
    refine CleanupPileSim.block_loop hrunL ?_
    hstep
    exact Runs.nil _
  exact ⟨M', h1, h2, h3, Calls.func (by rw [hmod]; decide) (drain_func hmod) (drain_type hmod) hbody,
    hpos', hO⟩

end Seahaven.WebassemblyProof.DrainSim
