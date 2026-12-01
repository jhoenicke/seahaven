import Seahaven.Webassembly.ComponentSim

/-!
# `getDestination` refines `Solver.getDestination`

The top card goes onto its king pile when it is the suit's next king; otherwise the walk
over the cards above it stops at the first one free in some pile: the destination is that
pile if the card is on top of it, else the extra cells.
-/

namespace Seahaven.Webassembly.GetDestSim

open Wasm Solver Layout Code Asm CleanupPileSim KingSpaceSim

/-- Accumulator of the walk: `(card, toPile, posFromTop)`. -/
abbrev DAcc := UInt8 × UInt8 × Int32

/-- Body of the walk (a copy of `GetDestination.destBody`). -/
def dBody (game : PosType) (globals : Globals) :
    Unit → DAcc → EStateM Error Globals (ForInStep DAcc) :=
  fun _ r =>
    have card := r.fst
    do
      have card := card + 1
      let toPile ← globals.card2pile.getE card.toUInt32
      let pd ← game.pileDepth.getE toPile.toUInt32
      let cd ← globals.card2depth.getE card.toUInt32
      have posFromTop : Int32 := pd.toInt32 - cd.toInt32
      if posFromTop > 0 then pure (.done ⟨card, toPile, posFromTop⟩)
      else pure (.yield ⟨card, toPile, posFromTop⟩)

/-- Explicit-loop twin of `getDestination` (a copy of `GetDestination.getDestExplicit`). -/
def dExplicit (game : PosType) (pile : UInt32) : EStateM Error Globals UInt8 := do
  let globals ← get
  let depth ← game.pileDepth.getE pile
  let card ← (← globals.pos2card.getE pile).getE (depth - 1).toUInt32
  have suit : UInt8 := SUIT card
  let k ← game.kings.getE suit.toUInt32
  if (card == k) = true then pure (10 + suit)
  else do
    let r ← Lean.Loop.forIn Lean.Loop.mk (⟨card, 0, 0⟩ : DAcc) (dBody game globals)
    pure (if (r.snd.snd == 1) = true then r.snd.fst else 14)

theorem d_eq_explicit : Solver.getDestination = dExplicit := rfl

/-- The locals of `getDestination`: `p pile card suit to pft`. -/
def gl (P pile c s : Nat) (x4 x5 : Val) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile), .i32 (BitVec.ofNat 32 c),
   .i32 (BitVec.ofNat 32 s), x4, x5]

theorem le_s_zero (x : Int32) : Num.relop .le_s x.toBitVec 0#32 = decide (x ≤ 0) := by
  have h0 : (0#32 : BitVec 32).toInt = 0 := by decide
  have h0' : (0 : Int32).toInt = 0 := by decide
  simp only [Num.relop, BitVec.sle, h0, show x.toBitVec.toInt = x.toInt from rfl]
  apply decide_eq_decide.2
  rw [Int32.le_iff_toInt_le, h0']

theorem pft_bv (pd cd : UInt8) :
    BitVec.ofNat 32 pd.toNat - BitVec.ofNat 32 cd.toNat = (pd.toInt32 - cd.toInt32).toBitVec := by
  rw [Int32.toBitVec_sub, u8_toInt32_toBitVec, u8_toInt32_toBitVec]

/-- One step of the walk; it continues while the card is not free (`posFromTop ≤ 0`). -/
theorem gd_iter {σ} (env : Env σ) (st : Store σ) (P pile s : Nat) (c tp cd pd : UInt8)
    (x4 x5 : Val) (hs : st.mem.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hc : c.toNat + 1 < 64) (htp : tp.toNat < 10)
    (hmcp : st.mem.get! (c.toNat + 1 + 2098624) = tp)
    (hmcd : st.mem.get! (c.toNat + 1 + 2098688) = cd)
    (hmpd : st.mem.get! (P + tp.toNat + 4) = pd) :
    Runs env gdWalk ⟨st, gl P pile c.toNat s x4 x5, []⟩
      (if pd.toInt32 - cd.toInt32 ≤ 0 then .br 0 else .normal,
        ⟨st, gl P pile (c.toNat + 1) s (.i32 (BitVec.ofNat 32 tp.toNat))
          (.i32 (pd.toInt32 - cd.toInt32).toBitVec), []⟩) := by
  simp only [gdWalk, gl, asm, List.cons_append, List.nil_append]
  iterate 8 hstep [hmcp]
  iterate 8 hstep [hmpd, hmcd]
  rw [pft_bv]
  iterate 4 hstep
  rw [le_s_zero]
  by_cases h : pd.toInt32 - cd.toInt32 ≤ 0
  · simp only [h, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)

/-- **The walk**, in inversion style, by induction on a bound of `64 - card`. -/
theorem gd_loop {σ} (env : Env σ) (st : Store σ) (g : Globals) (game : PosType) (P pile s : Nat)
    (hg : LayoutAt st.mem g) (hpos : PosAt st.mem P game) (hpiles : PileIdx g)
    (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) :
    ∀ n (c tp : UInt8) (pf : Int32) (x4 x5 : Val) (r : DAcc) (s' : Globals),
      64 - c.toNat ≤ n → c.toNat < 64 →
      Lean.Loop.forIn Lean.Loop.mk (⟨c, tp, pf⟩ : DAcc) (dBody game g) g = .ok r s' →
      s' = g ∧ RunsI env (.loop .empty gdWalk) ⟨st, gl P pile c.toNat s x4 x5, []⟩
        (.normal, ⟨st, gl P pile r.1.toNat s (.i32 (BitVec.ofNat 32 r.2.1.toNat))
          (.i32 r.2.2.toBitVec), []⟩) := by
  have hs : st.mem.size = 2162688 := hg.size
  intro n
  induction n with
  | zero => intro c _ _ _ _ _ _ hn hc; omega
  | succ n ih =>
    intro c tp pf x4 x5 r s' hn hc H
    rw [Lean.Loop.forIn_eq_of_monadTail] at H
    have hc1 : (c + 1).toUInt32.toNat = c.toNat + 1 := by
      show (c + 1).toNat = _; rw [UInt8.toNat_add]; simp; omega
    by_cases h64 : c.toNat + 1 < 64
    · have h64' : (c + 1).toUInt32.toNat < 64 := by rw [hc1]; exact h64
      simp only [dBody, bind, EStateM.bind, Vector.getE, getElem?_pos, h64', pure,
        EStateM.pure] at H
      simp only [hc1] at H
      generalize htp : g.card2pile[c.toNat + 1]'h64 = tp' at H
      have htp10 : tp'.toUInt32.toNat < 10 := by subst htp; exact hpiles _ h64
      simp only [getElem?_pos, htp10, EStateM.pure] at H
      have hmcp : st.mem.get! (c.toNat + 1 + 2098624) = tp' := by
        have := hg.card2pile _ h64
        simp only [u8, readLE_one, card2pileAddr] at this
        rw [show c.toNat + 1 + 2098624 = 2098624 + (c.toNat + 1) by omega, ← htp]
        exact UInt8.toNat_inj.1 this
      have hmcd : st.mem.get! (c.toNat + 1 + 2098688) = g.card2depth[c.toNat + 1]'h64 := by
        have := hg.card2depth _ h64
        simp only [u8, readLE_one, card2depthAddr] at this
        rw [show c.toNat + 1 + 2098688 = 2098688 + (c.toNat + 1) by omega]
        exact UInt8.toNat_inj.1 this
      have hmpd : st.mem.get! (P + tp'.toNat + 4) = game.pileDepth[tp'.toUInt32.toNat]'htp10 := by
        rw [show P + tp'.toNat + 4 = P + 4 + tp'.toUInt32.toNat by
          rw [UInt8.toNat_toUInt32]; omega]
        exact hpos.get_pileDepth htp10
      have hit := gd_iter env st P pile s c tp' (g.card2depth[c.toNat + 1]'h64)
        (game.pileDepth[tp'.toUInt32.toNat]'htp10) x4 x5 hs hP hPs h64 htp10 hmcp hmcd hmpd
      have hcc : (c + 1).toNat = c.toNat + 1 := hc1
      by_cases hgt : (game.pileDepth[tp'.toUInt32.toNat]'htp10).toInt32 -
          (g.card2depth[c.toNat + 1]'h64).toInt32 > 0
      · simp only [hgt, if_true] at H
        injection H with hr hs'
        subst hr hs'
        have hle : ¬ ((game.pileDepth[tp'.toUInt32.toNat]'htp10).toInt32 -
            (g.card2depth[c.toNat + 1]'h64).toInt32 ≤ 0) := by
          rw [Int32.not_le]; exact hgt
        rw [if_neg hle] at hit
        refine ⟨rfl, ?_⟩
        simp only [hcc]
        exact RunsI.loop_exit (np := 0) (nr := 0) (bt := .empty)
          (c := ⟨st, gl P pile c.toNat s x4 x5, []⟩) rfl hit
      · simp only [hgt, if_false] at H
        have hle : (game.pileDepth[tp'.toUInt32.toNat]'htp10).toInt32 -
            (g.card2depth[c.toNat + 1]'h64).toInt32 ≤ 0 := by
          rw [← Int32.not_lt]; exact hgt
        rw [if_pos hle] at hit
        obtain ⟨h1, hrun⟩ := ih (c + 1) _ _ _ _ r s' (by rw [hcc]; omega) (by rw [hcc]; exact h64) H
        rw [hcc] at hrun
        exact ⟨h1, RunsI.loop_again (np := 0) (nr := 0) rfl hit hrun⟩
    · have h64' : ¬ (c + 1).toUInt32.toNat < 64 := by rw [hc1]; exact h64
      simp only [dBody, bind, EStateM.bind, Vector.getE] at H
      rw [getElem?_neg g.card2pile (c + 1).toUInt32.toNat h64'] at H
      simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at H

theorem dec_mask (x : Nat) (h1 : 1 ≤ x) (h2 : x < 256) :
    (BitVec.ofNat 32 x - 1#32 &&& 255#32) = BitVec.ofNat 32 (x - 1) := by
  rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ofNat_sub_ofNat (by omega) h1,
    ofNat_and255 (by omega)]

theorem beq_one (x : Int32) : (x.toBitVec == 1#32) = (x == 1) := by
  by_cases h : x = 1
  · subst h; rfl
  · have h' : x.toBitVec ≠ 1#32 := fun e => h (Int32.toBitVec_inj.1 e)
    rw [beq_eq_false_iff_ne.2 h', beq_eq_false_iff_ne.2 h]

theorem getDest_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fGetDest - env.module.imports.length]? = some Code.getDestination.toFunc := by
  rw [hmod]; rfl

theorem getDest_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.getDestination.toFunc.typeIdx]? = some ⟨[.i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem getDest_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fGetDest = some ⟨[.i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

/-- The prefix: the top card `B` and its suit, up to the king test. -/
theorem gd_pre {σ} (env : Env σ) (st : Store σ) (P pile d : Nat) (B : UInt8)
    (hs : st.mem.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hpile : pile < 10)
    (hd : (st.mem.get! (P + pile + 4)).toNat = d) (hd1 : 1 ≤ d) (hd5 : d ≤ 5)
    (hB : st.mem.get! (pile * 5 + (d - 1) + 2098752) = B) (hB64 : B.toNat < 64) :
    Runs env gdPre ⟨st, gl P pile 0 0 (.i32 0#32) (.i32 0#32), []⟩
      (.normal, ⟨st, gl P pile B.toNat (B.toNat / 16) (.i32 0#32) (.i32 0#32),
        [.i32 (if B.toNat = (st.mem.get! (P + B.toNat / 16 + 28)).toNat then 1 else 0)]⟩) := by
  simp only [gdPre, gl, asm]
  iterate 11 hstep
  rw [hd]
  iterate 3 hstep [hB]
  iterate 10 hstep
  simp only [decide_eq_true_eq]
  exact Runs.nil _

theorem getDest_body :
    Code.getDestination.toFunc.body = gdPre ++
      [.if_ .empty [.local_get 3, .i32_const (UInt32.ofNat 10), .binop .i32 .add, .return_] [],
       .loop .empty gdWalk, .local_get 4, .i32_const (UInt32.ofNat 14), .local_get 5,
       .i32_const (UInt32.ofNat 1), .rel .i32 .eq, .select] := rfl

/-- **`getDestination` refines `Solver.getDestination`**, in inversion style. -/
theorem getDest_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (game : PosType) (P : Nat) (pile : UInt32) (hg : LayoutAt st.mem g)
    (hpos : PosAt st.mem P game) (hreal : RealCards g) (hpiles : PileIdx g)
    (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes) (hpile : pile.toNat < 10)
    {d : UInt8} {s' : Globals} (H : Solver.getDestination game pile g = .ok d s') :
    s' = g ∧ Calls env fGetDest [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat)] st
      ([.i32 (BitVec.ofNat 32 d.toNat)], st) := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 36 ≤ 2162688 := hPs
  have hs : st.mem.size = 2162688 := hg.size
  have hl : Code.getDestination.toFunc.locals.map ValType.default =
      [.i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0),
       .i32 (BitVec.ofNat 32 0)] := rfl
  rw [d_eq_explicit] at H
  simp only [dExplicit, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    Vector.getE, getElem?_pos, hpile, pure, EStateM.pure] at H
  generalize hD : game.pileDepth[pile.toNat]'hpile = D at H
  have hdep : (st.mem.get! (P + pile.toNat + 4)).toNat = D.toNat := by
    rw [show P + pile.toNat + 4 = P + 4 + pile.toNat by omega, hpos.get_pileDepth hpile, hD]
  have hidx : (D - 1).toUInt32.toNat = (D.toNat + 255) % 256 := by
    show (D - 1).toNat = _; rw [UInt8.toNat_sub]; simp; omega
  by_cases h5 : (D.toNat + 255) % 256 < 5
  · have h5' : (D - 1).toUInt32.toNat < 5 := by rw [hidx]; exact h5
    have hD256 : D.toNat < 256 := D.toNat_lt
    have hD1 : 1 ≤ D.toNat := by omega
    have hD5 : D.toNat ≤ 5 := by omega
    have hDi : (D.toNat + 255) % 256 = D.toNat - 1 := by omega
    simp only [getElem?_pos, h5'] at H
    simp only [hidx, hDi] at H
    generalize hBdef : (g.pos2card[pile.toNat]'hpile)[D.toNat - 1]'(by omega) = B at H
    obtain ⟨hB1, hB64⟩ := hreal pile.toNat (D.toNat - 1) hpile (by omega)
    rw [hBdef] at hB1 hB64
    have hB : st.mem.get! (pile.toNat * 5 + (D.toNat - 1) + 2098752) = B := by
      have := hg.pos2card pile.toNat (D.toNat - 1) hpile (by omega)
      simp only [u8, readLE_one, pos2cardAddr, hBdef] at this
      rw [show pile.toNat * 5 + (D.toNat - 1) + 2098752 = 2098752 + 5 * pile.toNat + (D.toNat - 1)
        by omega]
      exact UInt8.toNat_inj.1 this
    have hs16 : (SUIT B).toUInt32.toNat = B.toNat / 16 := SUIT_toNat B
    have hs4 : (SUIT B).toUInt32.toNat < 4 := by rw [hs16]; omega
    simp only [EStateM.pure] at H
    simp only [getElem?_pos, hs4, EStateM.pure] at H
    have hK : st.mem.get! (P + B.toNat / 16 + 28) = game.kings[(SUIT B).toUInt32.toNat]'hs4 := by
      rw [show P + B.toNat / 16 + 28 = P + 28 + (SUIT B).toUInt32.toNat by omega]
      exact hpos.get_kings hs4
    have hpre := gd_pre env st P pile.toNat D.toNat B hs hP' hPs' hpile hdep hD1 hD5 hB hB64
    rw [hK] at hpre
    generalize hKd : game.kings[(SUIT B).toUInt32.toNat]'hs4 = K at H hpre
    by_cases hk : (B == K) = true
    · -- the next king of the suit: its king pile
      have hBK : B.toNat = K.toNat := by rw [beq_iff_eq] at hk; rw [hk]
      simp only [hk, if_true, EStateM.pure] at H
      injection H with hd hs'
      subst hd hs'
      refine ⟨rfl, ?_⟩
      have hdn : (10 + SUIT B).toNat = B.toNat / 16 + 10 := by
        rw [UInt8.toNat_add, SUIT_toNat]; simp; omega
      rw [hdn]
      have hbody : Runs env Code.getDestination.toFunc.body
          ⟨st, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat)] ++
            Code.getDestination.toFunc.locals.map ValType.default, []⟩
          (.ret, ⟨st, gl P pile.toNat B.toNat (B.toNat / 16) (.i32 0#32) (.i32 0#32),
            [.i32 (BitVec.ofNat 32 (B.toNat / 16 + 10))]⟩) := by
        rw [hl, getDest_body]
        refine Runs.append hpre ?_
        rw [if_pos hBK]
        refine Runs.if_head_then (np := 0) (nr := 0) (sig := .ret) (s := [])
          (c1 := ⟨st, gl P pile.toNat B.toNat (B.toNat / 16) (.i32 0#32) (.i32 0#32),
            [.i32 (BitVec.ofNat 32 (B.toNat / 16 + 10))]⟩) rfl rfl (by decide) ?_ rfl
        simp only [gl]
        iterate 3 hstep
        exact Runs.cons_abrupt (RunsI.return_ _) (by simp)
      exact Calls.func (by rw [hmod]; decide) (getDest_func hmod) (getDest_type hmod) hbody
    · -- the walk
      have hBK : B.toNat ≠ K.toNat := fun h => hk (by rw [beq_iff_eq]; exact UInt8.toNat_inj.1 h)
      simp only [hk, Bool.false_eq_true, if_false, EStateM.bind] at H
      generalize hW : Lean.Loop.forIn Lean.Loop.mk _ (dBody game g) g = W at H
      cases W with
      | error e s => simp at H
      | ok r g1 =>
      simp only [EStateM.pure] at H
      injection H with hd hs'
      subst hd hs'
      obtain ⟨hg1, hloop⟩ := gd_loop env st g game P pile.toNat (B.toNat / 16) hg hpos hpiles hP' hPs'
        (64 - B.toNat) B 0 0 (.i32 0#32) (.i32 0#32) r g1 (Nat.le_refl _) hB64 hW
      subst hg1
      refine ⟨rfl, ?_⟩
      have hbody : Runs env Code.getDestination.toFunc.body
          ⟨st, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat)] ++
            Code.getDestination.toFunc.locals.map ValType.default, []⟩
          (.normal, ⟨st, gl P pile.toNat r.1.toNat (B.toNat / 16)
            (.i32 (BitVec.ofNat 32 r.2.1.toNat)) (.i32 r.2.2.toBitVec),
            [.i32 (BitVec.ofNat 32 (if (r.snd.snd == 1) = true then r.snd.fst else 14).toNat)]⟩) := by
        rw [hl, getDest_body]
        refine Runs.append hpre ?_
        simp only [hBK, if_false]
        refine Runs.if_head_else (np := 0) (nr := 0) (sig := .normal) (s := [])
          (c1 := ⟨st, gl P pile.toNat B.toNat (B.toNat / 16) (.i32 0#32) (.i32 0#32), []⟩) rfl rfl
          (Runs.nil _) ?_
        simp only [afterBlock, List.append_nil]
        refine Runs.cons hloop ?_
        simp only [gl, List.append_nil]
        iterate 6 hstep
        have he : Num.relop .eq r.snd.snd.toBitVec 1#32 = (r.snd.snd == 1) := beq_one _
        rw [he]
        by_cases h1 : (r.snd.snd == 1) = true
        · simp only [h1, if_true]; exact Runs.nil _
        · simp only [h1, Bool.false_eq_true, if_false]; exact Runs.nil _
      exact Calls.func (by rw [hmod]; decide) (getDest_func hmod) (getDest_type hmod) hbody
  · have h5' : ¬ (D - 1).toUInt32.toNat < 5 := by rw [hidx]; exact h5
    rw [getElem?_neg (g.pos2card[pile.toNat]'hpile) (D - 1).toUInt32.toNat h5'] at H
    simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at H

end Seahaven.Webassembly.GetDestSim
