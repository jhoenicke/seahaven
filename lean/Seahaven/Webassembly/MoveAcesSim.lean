import Seahaven.Webassembly.CleanupPileSim

/-!
# `removeFlute`, `moveAces` and `drain` refine their Lean counterparts

`removeFlute` lowers the pile by one card and calls `cleanupPile`
(`SolverRealSpec.removeFlute_eq`).
-/

namespace Seahaven.Webassembly.MoveAcesSim

open Wasm Solver Layout Code Asm CleanupPileSim

/-! ## The module -/

theorem cleanupPile_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fCleanupPile = some ⟨[.i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem removeFlute_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fRemoveFlute - env.module.imports.length]? = some Code.removeFlute.toFunc := by
  rw [hmod]; rfl

theorem removeFlute_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.removeFlute.toFunc.typeIdx]? = some ⟨[.i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

/-! ## `removeFlute` -/

/-- The memory after `removeFlute`'s two stores. -/
def rfMem (M : ByteArray) (P n : Nat) : ByteArray :=
  writeLE (M.set! (P + n + 4) (M.get! (P + n + 4) - UInt8.ofNat 1)) P 4
    (BitVec.ofNat 32 (readLE M P 4) - BitVec.ofNat 32 (readLE M (n * 4 + 1296) 4)).toNat

theorem rf_stores {σ} (env : Env σ) (st : Store σ) (P n : Nat) (hs : st.mem.size = 2162688)
    (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hn : n < 10) (r : Signal × Cfg σ)
    (h : Runs env [.local_get 0, .local_get 1, .call fCleanupPile]
      ⟨{ st with mem := rfMem st.mem P n }, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 n)], []⟩ r) :
    Runs env Code.removeFlute.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 n)], []⟩ r := by
  simp only [FnDef.toFunc, Code.removeFlute, asm]
  iterate 19 hstep
  simpa [rfMem, asm] using h

theorem removeFlute_sim {σ} (env : Env σ) (hmod : env.module = solverModule)
    (st : Store σ) (g : Globals) (game : PosType) (P : Nat) (pile : UInt32)
    (hg : LayoutAt st.mem g) (htab : TablesAt st.mem) (hpos : PosAt st.mem P game)
    (hreal : RealCards g) (hpiles : PileIdx g)
    (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes) (hpile : pile.toNat < 10)
    (hd1 : 1 ≤ (game.pileDepth[pile.toNat]'hpile).toNat)
    (hd5 : (game.pileDepth[pile.toNat]'hpile).toNat ≤ 6) :
    ∃ fk game' mem', (Solver.removeFlute pile).run (g, game) = .ok fk (g, game') ∧
      Calls env fRemoveFlute [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pile.toNat)] st
        ([.i32 (BitVec.ofNat 32 fk.toNat)], { st with mem := mem' }) ∧
      PosAt mem' P game' ∧ Outside P st.mem mem' := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 36 ≤ 2162688 := hPs
  have hs : st.mem.size = 2162688 := hg.size
  -- the position after the two stores
  have hpos1 : PosAt (rfMem st.mem P pile.toNat) P (removeFlutePre pile hpile game) := by
    have k1 := PosAt.set_pileDepth hpos hpile (game.pileDepth[pile.toNat]'hpile - 1) (by omega)
    have k2 := PosAt.set_hash k1 (game.hash - pileHashes[pile.toNat]'hpile) (by simp; omega)
    have hph : readLE st.mem (pile.toNat * 4 + 1296) 4 = (pileHashes[pile.toNat]'hpile).toNat := by
      have := htab.pileHashes pile.toNat hpile
      simp only [u32, pileHashesAddr] at this
      rw [show pile.toNat * 4 + 1296 = 1296 + 4 * pile.toNat by omega, this]
    have hv : (BitVec.ofNat 32 (readLE st.mem P 4) -
        BitVec.ofNat 32 (readLE st.mem (pile.toNat * 4 + 1296) 4)).toNat =
        (game.hash - pileHashes[pile.toNat]'hpile).toNat := by
      rw [show readLE st.mem P 4 = game.hash.toNat from hpos.hash, hph, ofNat_toNat32,
        ofNat_toNat32, ← UInt32.toBitVec_sub]; rfl
    simp only [rfMem, show P + pile.toNat + 4 = P + 4 + pile.toNat by omega,
      hpos.get_pileDepth hpile, hv]
    exact k2
  have hO1 : Outside P st.mem (rfMem st.mem P pile.toNat) :=
    (Outside.refl P st.mem |>.set _ ⟨by omega, by omega⟩).write ⟨by omega, by omega⟩
  -- the call of `cleanupPile` on it
  have hd' : ((removeFlutePre pile hpile game).pileDepth[pile.toNat]'hpile).toNat ≤ 5 := by
    simp only [removeFlutePre, Vector.getElem_set_self]
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; exact hd1)]
    have : (1 : UInt8).toNat = 1 := rfl
    omega
  obtain ⟨fk, game', mem', hrun, hcall, hpos', hO'⟩ := cleanup_sim env hmod
    { st with mem := rfMem st.mem P pile.toNat } g _ P pile (hg.outside hP hO1)
    (htab.outside hP hO1) hpos1 hreal hpiles hP hPs hpile hd'
  refine ⟨fk, game', mem', ?_, ?_, hpos', hO1.trans hO'⟩
  · rw [removeFlute_eq pile g game hpile]; exact hrun
  · have hbody := rf_stores env st P pile.toNat hs hP' hPs' hpile _ (by
      iterate 2 hstep
      exact Runs.cons (RunsI.call (cleanupPile_ftype hmod) (by simpa using hcall)) (Runs.nil _))
    have hl : Code.removeFlute.toFunc.locals.map ValType.default = [] := rfl
    exact Calls.func (by rw [hmod]; decide) (removeFlute_func hmod) (removeFlute_type hmod)
      (by rw [hl, List.append_nil]; exact hbody)

/-! ## The walk of `moveAces`

Locals: `p fk suit card found pile cd` (`Code.L2`). -/

/-- The locals of `moveAces`. -/
def ml (P fk s c fd : Nat) (x5 x6 : Val) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 fk), .i32 (BitVec.ofNat 32 s),
   .i32 (BitVec.ofNat 32 c), .i32 (BitVec.ofNat 32 fd), x5, x6]

/-- Past the king: the walk stops. -/
theorem walk_value {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P fk s c fd : Nat)
    (x5 x6 : Val) (hc : c < 64) (hv : 13 < c % 16) :
    Runs env maWalk ⟨{ st with mem := M }, ml P fk s c fd x5 x6, []⟩
      (.br 1, ⟨{ st with mem := M }, ml P fk s c fd x5 x6, []⟩) := by
  simp only [maWalk, ml, asm]
  iterate 5 hstep
  simp only [show 13 < c % 16 from hv, decide_true, if_true]
  exact Runs.br_if_taken rfl (by decide)

/-- The common head of an iteration: read the card's pile and depth. -/
theorem walk_head {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P fk s c fd pl cd1 cd2 : Nat)
    (x5 x6 : Val) (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hc : c < 64) (hv : c % 16 ≤ 13) (hpl : pl < 10) (h1 : cd1 < 256) (h2 : cd2 < 256)
    (hmcp : (M.get! (c + 2098624)).toNat = pl) (hmcd : (M.get! (c + 2098688)).toNat = cd1)
    (hmpd : (M.get! (P + pl + 4)).toNat = cd2) (is : List Instr) (r)
    (h : Runs env is ⟨{ st with mem := M }, ml P fk s c fd (.i32 (BitVec.ofNat 32 pl))
      (.i32 (BitVec.ofNat 32 (cd1 + 1) - BitVec.ofNat 32 cd2)), []⟩ r) :
    Runs env ([.local_get 3, .i32_const (UInt32.ofNat 15), .binop .i32 .and,
      .i32_const (UInt32.ofNat 13), .rel .i32 .gt_u, .br_if 1, .local_get 3,
      .load .i32 .w8 false ⟨0, 2098624⟩, .local_set 5, .local_get 3,
      .load .i32 .w8 false ⟨0, 2098688⟩, .i32_const (UInt32.ofNat 1), .binop .i32 .add,
      .local_get 0, .local_get 5, .binop .i32 .add, .load .i32 .w8 false ⟨0, 4⟩,
      .binop .i32 .sub, .local_set 6] ++ is)
      ⟨{ st with mem := M }, ml P fk s c fd x5 x6, []⟩ r := by
  simp only [ml, List.cons_append, List.nil_append]
  iterate 5 hstep
  simp only [show ¬ 13 < c % 16 by omega, decide_false, Bool.false_eq_true, if_false]
  refine Runs.br_if_not rfl ?_
  iterate 2 hstep
  rw [hmcp]
  iterate 3 hstep
  rw [hmcd]
  iterate 6 hstep
  rw [hmpd]
  iterate 2 hstep
  simpa [ml] using h

theorem walk_split : maWalk =
    [.local_get 3, .i32_const (UInt32.ofNat 15), .binop .i32 .and,
      .i32_const (UInt32.ofNat 13), .rel .i32 .gt_u, .br_if 1, .local_get 3,
      .load .i32 .w8 false ⟨0, 2098624⟩, .local_set 5, .local_get 3,
      .load .i32 .w8 false ⟨0, 2098688⟩, .i32_const (UInt32.ofNat 1), .binop .i32 .add,
      .local_get 0, .local_get 5, .binop .i32 .add, .load .i32 .w8 false ⟨0, 4⟩,
      .binop .i32 .sub, .local_set 6] ++
    [.local_get 6, .i32_const (UInt32.ofNat 0), .rel .i32 .gt_s,
      .if_ .empty (inc8 4 ++ inc8 3) [.local_get 6, .eqz .i32, .if_ .empty maOnTop [.br 3]],
      .br 0] := by
  simp only [maWalk, asm, List.cons_append, List.nil_append]

/-- A free card: count it. -/
theorem walk_free {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P fk s c fd pl cd1 cd2 : Nat)
    (x5 x6 : Val) (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hc : c < 64) (hv : c % 16 ≤ 13) (hpl : pl < 10) (h1 : cd1 < 256) (h2 : cd2 < 256)
    (hfd : fd < 256) (hmcp : (M.get! (c + 2098624)).toNat = pl)
    (hmcd : (M.get! (c + 2098688)).toNat = cd1) (hmpd : (M.get! (P + pl + 4)).toNat = cd2)
    (hfree : cd2 ≤ cd1) :
    Runs env maWalk ⟨{ st with mem := M }, ml P fk s c fd x5 x6, []⟩
      (.br 0, ⟨{ st with mem := M }, ml P fk s (c + 1) ((fd + 1) % 256)
        (.i32 (BitVec.ofNat 32 pl)) (.i32 (BitVec.ofNat 32 (cd1 + 1 - cd2))), []⟩) := by
  rw [walk_split]
  refine walk_head env st M P fk s c fd pl cd1 cd2 x5 x6 hs hP hPs hc hv hpl h1 h2 hmcp hmcd hmpd _ _ ?_
  simp only [ml]
  iterate 3 hstep
  simp only [show 0 < cd1 + 1 - cd2 by omega, decide_true, if_true]
  refine Runs.if_then (c1 := ?c1) rfl (by decide) ?thn ?rest
  case thn =>
    simp only [asm, List.cons_append, List.nil_append]
    iterate 12 hstep
    exact Runs.nil _
  exact Runs.br_head _

/-- A buried card: the walk stops. -/
theorem walk_buried {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P fk s c fd pl cd1 cd2 : Nat)
    (x5 x6 : Val) (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hc : c < 64) (hv : c % 16 ≤ 13) (hpl : pl < 10) (h1 : cd1 < 256) (h2 : cd2 < 256)
    (hmcp : (M.get! (c + 2098624)).toNat = pl)
    (hmcd : (M.get! (c + 2098688)).toNat = cd1) (hmpd : (M.get! (P + pl + 4)).toNat = cd2)
    (hbur : cd1 + 1 < cd2) :
    Runs env maWalk ⟨{ st with mem := M }, ml P fk s c fd x5 x6, []⟩
      (.br 1, ⟨{ st with mem := M }, ml P fk s c fd (.i32 (BitVec.ofNat 32 pl))
        (.i32 (BitVec.ofNat 32 (cd1 + 1) - BitVec.ofNat 32 cd2)), []⟩) := by
  rw [walk_split]
  refine walk_head env st M P fk s c fd pl cd1 cd2 x5 x6 hs hP hPs hc hv hpl h1 h2 hmcp hmcd hmpd _ _ ?_
  simp only [ml]
  iterate 3 hstep
  have hg : Num.relop .gt_s (BitVec.ofNat 32 (cd1 + 1) - BitVec.ofNat 32 cd2) 0#32 = false :=
    gt_s_neg hbur (by omega)
  rw [hg]
  simp only [Bool.false_eq_true, if_false]
  refine Runs.if_head_else (np := 0) (nr := 0) (sig := .br 2) (s := [])
    (c1 := ⟨{ st with mem := M }, ml P fk s c fd (.i32 (BitVec.ofNat 32 pl))
      (.i32 (BitVec.ofNat 32 (cd1 + 1) - BitVec.ofNat 32 cd2)), []⟩) rfl rfl ?_ rfl
  simp only [ml]
  iterate 2 hstep
  have he : (BitVec.ofNat 32 (cd1 + 1) - BitVec.ofNat 32 cd2 == 0) = false := eqz_neg hbur (by omega)
  simp only [he, Bool.false_eq_true, if_false]
  exact Runs.if_head_else (np := 0) (nr := 0) (sig := .br 3) (s := []) rfl rfl (Runs.br_head _) rfl

theorem removeFlute_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fRemoveFlute = some ⟨[.i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

/-- A card on top of its pile: onto the foundation, `removeFlute`, next card. -/
theorem walk_ontop {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (M M' : ByteArray) (P fk fk1 s c fd pl cd1 cd2 : Nat)
    (x5 x6 : Val) (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hs4 : s < 4) (hc : c < 64) (hv : c % 16 ≤ 13) (hpl : pl < 10) (h1 : cd1 < 256) (h2 : cd2 < 256)
    (hfk : fk < 65536) (hfk1 : fk1 < 65536)
    (hmcp : (M.get! (c + 2098624)).toNat = pl)
    (hmcd : (M.get! (c + 2098688)).toNat = cd1) (hmpd : (M.get! (P + pl + 4)).toNat = cd2)
    (hon : cd2 = cd1 + 1)
    (hcall : Calls env fRemoveFlute [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 pl)]
      { st with mem := M.set! (P + s + 24) (UInt8.ofNat c) }
      ([.i32 (BitVec.ofNat 32 fk1)], { st with mem := M' })) :
    Runs env maWalk ⟨{ st with mem := M }, ml P fk s c fd x5 x6, []⟩
      (.br 0, ⟨{ st with mem := M' }, ml P (fk &&& fk1) s (c + 1) 0 (.i32 (BitVec.ofNat 32 pl))
        (.i32 (BitVec.ofNat 32 0)), []⟩) := by
  rw [walk_split]
  refine walk_head env st M P fk s c fd pl cd1 cd2 x5 x6 hs hP hPs hc hv hpl h1 h2 hmcp hmcd hmpd _ _ ?_
  simp only [ml, hon]
  iterate 3 hstep
  simp only [Nat.sub_self, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false]
  refine Runs.if_head_else (np := 0) (nr := 0) (sig := .normal) (s := [])
    (c1 := ⟨{ st with mem := M' }, ml P (fk &&& fk1) s (c + 1) 0 (.i32 (BitVec.ofNat 32 pl))
      (.i32 (BitVec.ofNat 32 0)), []⟩) rfl rfl ?_ ?_
  · simp only [ml]
    iterate 2 hstep
    refine Runs.if_head_then (np := 0) (nr := 0) (sig := .normal) (s := [])
      (c1 := ⟨{ st with mem := M' }, ml P (fk &&& fk1) s (c + 1) 0 (.i32 (BitVec.ofNat 32 pl))
        (.i32 (BitVec.ofNat 32 0)), []⟩) rfl rfl (by decide) ?_ (Runs.nil _)
    simp only [maOnTop, asm, List.cons_append, List.nil_append, ml]
    iterate 8 hstep
    refine Runs.cons (RunsI.call (removeFlute_ftype hmod) hcall) ?_
    simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.length_cons, List.length_nil]
    iterate 10 hstep
    exact Runs.nil _
  · exact Runs.br_head _

/-! ## The walk loop -/

theorem cardDepth_toInt (x y : UInt8) :
    (x.toUInt32.toInt32 + 1 - y.toInt32).toInt = (x.toNat : Int) + 1 - y.toNat := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hxs : (x.toUInt32.toInt32).toInt = (x.toNat : Int) := by
    have hbmod : (x.toUInt32.toInt32).toInt = ((x.toUInt32.toNat : Int)).bmod (2 ^ 32) := by
      show (x.toUInt32.toInt32).toBitVec.toInt = _
      rw [BitVec.toInt_eq_toNat_bmod]; rfl
    rw [hbmod, UInt8.toNat_toUInt32]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hys : (y.toInt32).toInt = (y.toNat : Int) := UInt8.toInt_toInt32 y
  have h1 : (x.toUInt32.toInt32 + 1).toInt = (x.toNat : Int) + 1 := by
    rw [Int32.toInt_add, hxs, Int32.toInt_one]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [Int32.toInt_sub, h1, hys]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem cardDepth_pos (x y : UInt8) :
    (x.toUInt32.toInt32 + 1 - y.toInt32 > 0) ↔ y.toNat ≤ x.toNat := by
  rw [gt_iff_lt, Int32.lt_iff_toInt_lt, cardDepth_toInt, show ((0 : Int32).toInt = 0) from by decide]
  omega

theorem cardDepth_zero (x y : UInt8) :
    ((x.toUInt32.toInt32 + 1 - y.toInt32 == 0) = true) ↔ y.toNat = x.toNat + 1 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have := congrArg Int32.toInt h
    rw [cardDepth_toInt, show ((0 : Int32).toInt = 0) from by decide] at this
    omega
  · intro h
    apply Int32.toInt_inj.1
    rw [cardDepth_toInt, show ((0 : Int32).toInt = 0) from by decide]
    omega

/-- Every value card's depth is at most 5 (the extras sit at depth 5). -/
def DepthsLe5 (g : Globals) : Prop :=
  ∀ i (h : i < 64), 1 ≤ i % 16 → i % 16 ≤ 13 → (g.card2depth[i]'h).toNat ≤ 5

/-- **The walk of `moveAces`**, in inversion style: the Lean loop's run is given and
unfolded one iteration at a time, by strong induction on `14 - card % 16`. -/
theorem walk_loop {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (P : Nat) (su : UInt32)
    (hg0 : LayoutAt st.mem g) (htab0 : TablesAt st.mem) (hreal : RealCards g)
    (hpiles : PileIdx g) (hcd5 : DepthsLe5 g)
    (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes) (hs4 : su.toNat < 4) :
    ∀ n (c : Nat) (fd : UInt8) (fk : UInt16) (game : PosType) (M : ByteArray) (x5 x6 : Val)
      (r : MoveAcesAcc) (st' : Globals × PosType),
      14 - c % 16 = n → 1 ≤ c % 16 → c % 16 ≤ 14 → c < 64 →
      Outside P st.mem M → PosAt M P game →
      Lean.Loop.forIn Lean.Loop.mk (⟨fk, g, game, UInt8.ofNat c, fd⟩ : MoveAcesAcc)
        (moveAcesBody su) (g, game) = .ok r st' →
      ∃ (c' : Nat) (M' : ByteArray) (y5 y6 : Val),
        r.2.1 = g ∧ st' = (g, r.2.2.1) ∧ r.2.2.2.1 = UInt8.ofNat c' ∧ 1 ≤ c' % 16 ∧
        c' % 16 ≤ 14 ∧ c' < 64 ∧ Outside P st.mem M' ∧ PosAt M' P r.2.2.1 ∧
        RunsI env (.loop .empty maWalk)
          ⟨{ st with mem := M }, ml P fk.toNat su.toNat c fd.toNat x5 x6, []⟩
          (.br 0, ⟨{ st with mem := M' }, ml P r.1.toNat su.toNat c' r.2.2.2.2.toNat y5 y6, []⟩) := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 36 ≤ 2162688 := hPs
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro c fd fk game M x5 x6 r st' hn hv1 hv14 hc64 hO hpos H
  have hlay := hg0.outside hP hO
  have hs : M.size = 2162688 := hlay.size
  have hc' : (UInt8.ofNat c).toUInt32.toNat = c := by
    rw [UInt8.toNat_toUInt32, UInt8.toNat_ofNat']; omega
  by_cases hv : c % 16 ≤ 13
  · -- one Lean iteration
    have hvl : VALUE (UInt8.ofNat c) ≤ 13 := by
      rw [UInt8.le_iff_toNat_le, VALUE_toNat, UInt8.toNat_ofNat']; simp; omega
    have hc64' : (UInt8.ofNat c).toUInt32.toNat < 64 := by rw [hc']; exact hc64
    rw [Lean.Loop.forIn_eq_of_monadTail] at H
    simp only [moveAcesBody, hvl, bind, EStateM.bind, pure, EStateM.pure, Vector.getE,
      getElem?_pos, hc64', reduceIte] at H
    simp only [hc'] at H
    generalize hpile8 : g.card2pile[c]'hc64 = pile8 at H
    have hp10 : pile8.toUInt32.toNat < 10 := by subst hpile8; exact hpiles c hc64
    simp only [getElem?_pos, hp10] at H
    generalize hcd1 : g.card2depth[c]'hc64 = cd1 at H
    generalize hcd2 : game.pileDepth[pile8.toUInt32.toNat]'hp10 = cd2 at H
    simp only [EStateM.pure] at H
    have hp8 : pile8.toNat < 10 := hp10
    -- the same values in the wasm memory
    have hmcd : (M.get! (c + 2098688)).toNat = cd1.toNat := by
      have := hlay.card2depth c hc64
      simp only [u8, readLE_one, card2depthAddr] at this
      rw [show c + 2098688 = 2098688 + c by omega, this, hcd1]
    have hmcp : (M.get! (c + 2098624)).toNat = pile8.toNat := by
      have := hlay.card2pile c hc64
      simp only [u8, readLE_one, card2pileAddr] at this
      rw [show c + 2098624 = 2098624 + c by omega, this, hpile8]
    have hmpd : (M.get! (P + pile8.toNat + 4)).toNat = cd2.toNat := by
      rw [show P + pile8.toNat + 4 = P + 4 + pile8.toUInt32.toNat by
        rw [UInt8.toNat_toUInt32]; omega, hpos.get_pileDepth hp10, hcd2]
    have hcd1_256 := cd1.toNat_lt
    have hcd2_256 := cd2.toNat_lt
    have hc1 : UInt8.ofNat c + 1 = UInt8.ofNat (c + 1) := by
      apply UInt8.toNat_inj.1
      rw [UInt8.toNat_add, UInt8.toNat_ofNat', UInt8.toNat_ofNat']; simp
    rcases Nat.lt_or_ge cd1.toNat cd2.toNat with hlt | hfree
    · rcases Nat.lt_or_ge (cd1.toNat + 1) cd2.toNat with hbur | hon
      · -- the card is buried: the walk stops
        have hnp : ¬ (cd1.toUInt32.toInt32 + 1 - cd2.toInt32 > 0) := fun h => by
          have := (cardDepth_pos cd1 cd2).1 h; omega
        have hnz : ¬ ((cd1.toUInt32.toInt32 + 1 - cd2.toInt32 == 0) = true) := fun h => by
          have := (cardDepth_zero cd1 cd2).1 h; omega
        simp only [hnp, hnz, reduceIte, Bool.false_eq_true] at H
        injection H with hr hst
        subst hr hst
        exact ⟨c, M, _, _, rfl, rfl, rfl, hv1, hv14, hc64, hO, hpos,
          RunsI.of_eq (RunsI.loop_out (np := 0) (nr := 0) (k := 0) rfl
            (walk_buried env st M P fk.toNat su.toNat c fd.toNat pile8.toNat cd1.toNat cd2.toNat
              x5 x6 hs hP' hPs' hc64 hv hp8 hcd1_256 hcd2_256 hmcp hmcd hmpd hbur)) rfl⟩
      · -- the card is on top of its pile
        have hon' : cd2.toNat = cd1.toNat + 1 := by omega
        have hnp : ¬ (cd1.toUInt32.toInt32 + 1 - cd2.toInt32 > 0) := fun h => by
          have := (cardDepth_pos cd1 cd2).1 h; omega
        have hz : (cd1.toUInt32.toInt32 + 1 - cd2.toInt32 == 0) = true := (cardDepth_zero cd1 cd2).2 hon'
        simp only [hnp, hz, reduceIte, Vector.setE, hs4, dif_pos, EStateM.bind, EStateM.pure, set,
          EStateM.set, pure] at H
        -- `removeFlute` on the position with the new foundation card
        have hposA : PosAt (M.set! (P + su.toNat + 24) (UInt8.ofNat c)) P
            { game with aces := game.aces.set su.toNat (UInt8.ofNat c) hs4 } := by
          rw [show P + su.toNat + 24 = P + 24 + su.toNat by omega]
          exact PosAt.set_aces hpos hs4 _ (by omega)
        have hOA : Outside P st.mem (M.set! (P + su.toNat + 24) (UInt8.ofNat c)) :=
          hO.set _ ⟨by omega, by omega⟩
        have hcd5c : cd1.toNat ≤ 5 := by rw [← hcd1]; exact hcd5 c hc64 hv1 hv
        obtain ⟨fk1, game1, mem1, hrunRF, hcallRF, hpos1, hO1⟩ := removeFlute_sim env hmod
          { st with mem := M.set! (P + su.toNat + 24) (UInt8.ofNat c) } g _ P pile8.toUInt32
          (hg0.outside hP hOA) (htab0.outside hP hOA) hposA hreal hpiles hP hPs hp10
          (by simp only; rw [hcd2]; omega) (by simp only; rw [hcd2]; omega)
        rw [show Solver.removeFlute pile8.toUInt32 (g, { game with
            aces := game.aces.set su.toNat (UInt8.ofNat c) hs4 }) = .ok fk1 (g, game1) from hrunRF] at H
        simp only [get, getThe, MonadStateOf.get, EStateM.get] at H
        rw [hc1] at H
        obtain ⟨c', M', y5, y6, h1, h2, h3, h4, h5, h6, h7, h8, hrun⟩ :=
          ih (14 - (c + 1) % 16) (by omega) (c + 1) 0 (fk &&& fk1) game1 mem1 _ _ r st' rfl (by omega)
            (by omega) (by omega) (hOA.trans hO1) hpos1 H
        refine ⟨c', M', y5, y6, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
        rw [UInt16.toNat_and] at hrun
        exact RunsI.loop_again (np := 0) (nr := 0) rfl
          (walk_ontop env hmod st M mem1 P fk.toNat fk1.toNat su.toNat c fd.toNat pile8.toNat
            cd1.toNat cd2.toNat x5 x6 hs hP' hPs' hs4 hc64 hv hp8 hcd1_256 hcd2_256 fk.toNat_lt
            fk1.toNat_lt hmcp hmcd hmpd hon' hcallRF) hrun
    · -- the card is free: count it
      have hp' : cd1.toUInt32.toInt32 + 1 - cd2.toInt32 > 0 := (cardDepth_pos cd1 cd2).2 hfree
      simp only [hp', reduceIte] at H
      rw [hc1] at H
      have hfd1 : (fd + 1).toNat = (fd.toNat + 1) % 256 := by rw [UInt8.toNat_add]; rfl
      obtain ⟨c', M', y5, y6, h1, h2, h3, h4, h5, h6, h7, h8, hrun⟩ :=
        ih (14 - (c + 1) % 16) (by omega) (c + 1) (fd + 1) fk game M _ _ r st' rfl (by omega)
          (by omega) (by omega) hO hpos H
      refine ⟨c', M', y5, y6, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
      rw [hfd1] at hrun
      exact RunsI.loop_again (np := 0) (nr := 0) rfl
        (walk_free env st M P fk.toNat su.toNat c fd.toNat pile8.toNat cd1.toNat cd2.toNat x5 x6 hs
          hP' hPs' hc64 hv hp8 hcd1_256 hcd2_256 fd.toNat_lt hmcp hmcd hmpd hfree) hrun
  · -- past the king: the walk stops
    have hvl : ¬ VALUE (UInt8.ofNat c) ≤ 13 := by
      rw [UInt8.le_iff_toNat_le, VALUE_toNat, UInt8.toNat_ofNat']; simp; omega
    rw [Lean.Loop.forIn_eq_of_monadTail] at H
    simp only [moveAcesBody, hvl, bind, EStateM.bind, pure, EStateM.pure, reduceIte] at H
    injection H with hr hst
    subst hr hst
    exact ⟨c, M, x5, x6, rfl, rfl, rfl, hv1, hv14, hc64, hO, hpos,
      RunsI.of_eq (RunsI.loop_out (np := 0) (nr := 0) (k := 0) rfl
        (walk_value env st M P fk.toNat su.toNat c fd.toNat x5 x6 hc64 (by omega))) rfl⟩

/-! ## `ctz`: the wasm instruction and `Solver.ctz` -/

theorem div2_mod_pow (x j : Nat) : x / 2 % 2 ^ j = x % 2 ^ (j + 1) / 2 := by
  rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]

theorem nctz_go : ∀ j k x acc, j < k → x % 2 ^ (j + 1) = 2 ^ j → Num.ctz.go k x acc = acc + j := by
  intro j
  induction j with
  | zero =>
    intro k x acc hk hx
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero] at hx
    simp [Num.ctz.go, hx]
  | succ j ih =>
    intro k x acc hk hx
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h2 : x % 2 = 0 := by
      have hd : 2 ∣ 2 ^ (j + 1 + 1) :=
        ⟨2 ^ (j + 1), by rw [Nat.pow_succ 2 (j + 1)]; exact Nat.mul_comm _ _⟩
      rw [← Nat.mod_mod_of_dvd x hd, hx, Nat.pow_succ, Nat.mul_mod_left]
    have hx' : x / 2 % 2 ^ (j + 1) = 2 ^ j := by
      rw [div2_mod_pow, hx, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    simp only [Num.ctz.go, h2, show ¬ (0 = 1) from by omega, if_false]
    rw [ih k (x / 2) (acc + 1) (by omega) hx']
    omega

theorem sctz_go : ∀ j n v, v % 2 ^ (j + 1) = 2 ^ j → Solver.ctz.go n v = n + j := by
  intro j
  induction j with
  | zero =>
    intro n v hv
    simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero] at hv
    rw [Solver.ctz.go]; simp [hv]
  | succ j ih =>
    intro n v hv
    have h2 : v % 2 = 0 := by
      have hd : 2 ∣ 2 ^ (j + 1 + 1) :=
        ⟨2 ^ (j + 1), by rw [Nat.pow_succ 2 (j + 1)]; exact Nat.mul_comm _ _⟩
      rw [← Nat.mod_mod_of_dvd v hd, hv, Nat.pow_succ, Nat.mul_mod_left]
    have hv0 : v ≠ 0 := by
      intro h; subst h; have := Nat.two_pow_pos (j + 1); simp at hv; omega
    have hv' : v / 2 % 2 ^ (j + 1) = 2 ^ j := by
      rw [div2_mod_pow, hv, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    rw [Solver.ctz.go]
    simp only [h2, hv0, beq_iff_eq, show ¬ (0 = 1) from by omega, if_false]
    rw [ih (n + 1) (v / 2) hv']
    omega

theorem low_bit (b : UInt8) (hb : b ≠ 0) (h16 : b.toNat < 16) :
    ∃ j, j < 4 ∧ b.toNat % 2 ^ (j + 1) = 2 ^ j := by
  have hb0 : b.toNat ≠ 0 := fun h => hb (UInt8.toNat_inj.1 (by rw [h]; rfl))
  have : ∀ t, t < 16 → t ≠ 0 → ∃ j, j < 4 ∧ t % 2 ^ (j + 1) = 2 ^ j := by decide
  exact this _ h16 hb0

theorem ctz_wasm (w : BitVec 32) (b : UInt8) (hb : b ≠ 0) (h16 : b.toNat < 16)
    (hw : w.toNat % 256 = b.toNat) : Num.ctz w = Solver.ctz b := by
  obtain ⟨j, hj4, hj⟩ := low_bit b hb h16
  have hwj : w.toNat % 2 ^ (j + 1) = 2 ^ j := by
    have hd : 2 ^ (j + 1) ∣ 256 := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl]; exact Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hd, hw, hj]
  unfold Num.ctz Solver.ctz
  rw [nctz_go j 32 _ 0 (by omega) hwj, sctz_go j 0 _ hj]

theorem ctz_lt4 (b : UInt8) (hb : b ≠ 0) (h16 : b.toNat < 16) : Solver.ctz b < 4 := by
  obtain ⟨j, hj4, hj⟩ := low_bit b hb h16
  unfold Solver.ctz; rw [sctz_go j 0 _ hj]; omega

/-! ## `moveAces` -/

/-- The new `busyAces` byte as the wasm computes it. -/
def busyDec (x : UInt8) (s : Nat) : UInt8 :=
  UInt8.ofNat (BitVec.ofNat 32 x.toNat - 1#32 <<< s).toNat

set_option maxRecDepth 100000 in
theorem busyDec_all : ∀ n, n < 256 → ∀ s, s < 4 →
    busyDec (UInt8.ofNat n) s = UInt8.ofNat n - (1 : UInt8) <<< UInt8.ofNat s := by
  decide

theorem busyDec_eq {s : Nat} (hs : s < 4) (x : UInt8) :
    UInt8.ofNat (BitVec.ofNat 32 x.toNat - 1#32 <<< s).toNat = x - (1 : UInt8) <<< UInt8.ofNat s := by
  have := busyDec_all x.toNat x.toNat_lt s hs
  rwa [UInt8.ofNat_toNat] at this

/-- The memory after `moveAces`' postlude (`c` is the card after the walk). -/
def maMem (M : ByteArray) (P s c fd : Nat) : ByteArray :=
  let M1 := (M.set! (P + 32) (M.get! (P + 32) - UInt8.ofNat fd)).set! (P + s + 24) (UInt8.ofNat (c - 1))
  let M2 := if (c - 1) % 16 = 13 then M1.set! (P + s + 28) (UInt8.ofNat (c - 1)) else M1
  M2.set! (P + 34) (M2.get! (P + 34) - (1 : UInt8) <<< UInt8.ofNat s)

theorem ma_post {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P fk s c fd : Nat) (x5 x6 : Val)
    (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hs4 : s < 4)
    (hc1 : 1 ≤ c) (hc : c < 64) (hfd : fd < 256) (hfk : fk < 65536) :
    Runs env maPost ⟨{ st with mem := M }, ml P fk s c fd x5 x6, []⟩
      (.normal, ⟨{ st with mem := maMem M P s c fd }, ml P fk s (c - 1) fd x5 x6,
        [.i32 (BitVec.ofNat 32 fk)]⟩) := by
  simp only [maPost, maMem, ml, asm]
  iterate 22 hstep
  by_cases hk : (c - 1) % 16 = 13
  · simp only [hk, decide_true, if_true]
    refine Runs.if_then (c1 := ?c1) rfl (by decide) ?thn ?rest
    case thn =>
      iterate 5 hstep
      exact Runs.nil _
    iterate 10 hstep
    rw [and7 hs4, busyDec_eq hs4]
    hstep
    exact Runs.nil _
  · simp only [hk, decide_false, Bool.false_eq_true, if_false]
    refine Runs.if_else (c1 := ?c2) rfl ?els ?rest2
    case els => exact Runs.nil _
    iterate 10 hstep
    rw [and7 hs4, busyDec_eq hs4]
    hstep
    exact Runs.nil _

theorem ma_pre {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P s : Nat) (A : UInt8) (z : Val)
    (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hs4 : s < 4)
    (hctz : Num.ctz (BitVec.ofNat 32 (M.get! (P + 34)).toNat) = s)
    (hA : M.get! (P + s + 24) = A) (hA64 : A.toNat < 64) :
    Runs env maPre ⟨{ st with mem := M }, ml P 0 0 0 0 z z, []⟩
      (.normal, ⟨{ st with mem := M }, ml P 65535 s (A.toNat + 1) 0 z z, []⟩) := by
  simp only [maPre, ml, asm]
  iterate 5 hstep
  rw [show Num.unop IUnOp.ctz (BitVec.ofNat 32 (M.get! (P + 34)).toNat) = BitVec.ofNat 32 s by
    simp only [Num.unop, hctz]]
  iterate 5 hstep
  rw [hA]
  iterate 7 hstep
  exact Runs.nil _

theorem moveAces_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fMoveAces - env.module.imports.length]? = some Code.moveAces.toFunc := by
  rw [hmod]; rfl

theorem moveAces_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.moveAces.toFunc.typeIdx]? = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem moveAces_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fMoveAces = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem moveAces_body : Code.moveAces.toFunc.body = maPre ++ (.block .empty [.loop .empty maWalk] :: maPost) := by
  simp only [FnDef.toFunc, Code.moveAces, asm, List.append_assoc, List.cons_append, List.nil_append]

/-- **`moveAces` refines `Solver.moveAces`**, in inversion style: given the Lean run, the
wasm call returns the same forced-kings word and leaves the Lean result in the position. -/
theorem moveAces_sim {σ} (env : Env σ) (hmod : env.module = solverModule)
    (st : Store σ) (g : Globals) (game : PosType) (P : Nat)
    (hg : LayoutAt st.mem g) (htab : TablesAt st.mem) (hpos : PosAt st.mem P game)
    (hreal : RealCards g) (hpiles : PileIdx g) (hcd5 : DepthsLe5 g)
    (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes)
    (hb0 : game.busyAces ≠ 0) (hb16 : game.busyAces.toNat < 16)
    (haces : ∀ i (h : i < 4), (game.aces[i]'h).toNat < 64 ∧ (game.aces[i]'h).toNat % 16 ≤ 13)
    {fk : UInt16} {s' : Globals × PosType} (hm : Solver.moveAces (g, game) = .ok fk s') :
    ∃ mem', s'.1 = g ∧
      Calls env fMoveAces [.i32 (BitVec.ofNat 32 P)] st
        ([.i32 (BitVec.ofNat 32 fk.toNat)], { st with mem := mem' }) ∧
      PosAt mem' P s'.2 ∧ Outside P st.mem mem' := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 36 ≤ 2162688 := hPs
  have hs : st.mem.size = 2162688 := hg.size
  -- the Lean side: the walk and the postlude
  have h4 : ctz game.busyAces < 4 := ctz_lt4 _ hb0 hb16
  have hctz : Num.ctz (BitVec.ofNat 32 (st.mem.get! (P + 34)).toNat) = ctz game.busyAces := by
    rw [hpos.get_busyAces]; exact ctz_wasm _ _ hb0 hb16 (by simp)
  generalize hsuit : ctz game.busyAces = s at h4 hm hctz
  have hs4 : (UInt32.ofNat s).toNat < 4 := by rw [UInt32.toNat_ofNat']; omega
  have hsN : (UInt32.ofNat s).toNat = s := by rw [UInt32.toNat_ofNat']; omega
  rw [moveAces_eq_explicit] at hm
  unfold moveAcesExplicit at hm
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, Vector.getE,
    getElem?_pos, hs4, pure, EStateM.pure, hsuit] at hm
  simp only [hsN] at hm
  obtain ⟨hA64, hA13⟩ := haces s h4
  generalize hA : game.aces[s]'h4 = A at hm hA64 hA13
  have hA1 : A + 1 = UInt8.ofNat (A.toNat + 1) := by
    apply UInt8.toNat_inj.1; rw [UInt8.toNat_add, UInt8.toNat_ofNat']; simp
  rw [hA1] at hm
  generalize hW : Lean.Loop.forIn Lean.Loop.mk _ (moveAcesBody _) _ = W at hm
  cases W with
  | error e st' => simp at hm
  | ok r st' =>
  obtain ⟨c', M', y5, y6, h1, h2, h3, hc1, hc14, hc64, hO', hpos', hrunW⟩ :=
    walk_loop env hmod st g P (UInt32.ofNat s) hg htab hreal hpiles hcd5 hP hPs hs4 _ (A.toNat + 1) 0
      65535 game st.mem (.i32 (BitVec.ofNat 32 0)) (.i32 (BitVec.ofNat 32 0)) r st' rfl (by omega)
      (by omega) (by omega) (Outside.refl _ _) hpos hW
  obtain ⟨fk2, g2, G2, card2, f2⟩ := r
  simp only at h1 h2 h3 hpos' hrunW
  subst h1 h2 h3
  simp only [hsN, show (65535 : UInt16).toNat = 65535 from rfl,
    show (0 : UInt8).toNat = 0 from rfl] at hrunW
  have hc0 : 1 ≤ c' := by omega
  have hc'1 : UInt8.ofNat c' - 1 = UInt8.ofNat (c' - 1) := by
    apply UInt8.toNat_inj.1
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat']; simp; omega),
      UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    simp; omega
  simp only [Vector.setE, hs4, dif_pos, EStateM.bind, set, EStateM.set, EStateM.pure, hsN, hc'1] at hm
  -- the wasm run, for a given final memory
  have hAst : st.mem.get! (P + s + 24) = A := by
    rw [show P + s + 24 = P + 24 + s by omega, hpos.get_aces h4, hA]
  have hrun : Runs env Code.moveAces.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 P)] ++ Code.moveAces.toFunc.locals.map ValType.default, []⟩
      (.normal, ⟨{ st with mem := maMem M' P s c' f2.toNat }, ml P fk2.toNat s (c' - 1) f2.toNat y5 y6,
        [.i32 (BitVec.ofNat 32 fk2.toNat)]⟩) := by
    rw [moveAces_body]
    refine Runs.append (ma_pre env st st.mem P s A (.i32 (BitVec.ofNat 32 0)) hs hP' hPs' h4 hctz hAst
      hA64) ?_
    refine CleanupPileSim.block_loop hrunW ?_
    exact ma_post env st M' P fk2.toNat s c' f2.toNat y5 y6 (by rw [hO'.1, hs]) hP' hPs' h4 hc0 hc64
      f2.toNat_lt fk2.toNat_lt
  have hO'' : Outside P st.mem (maMem M' P s c' f2.toNat) := by
    simp only [maMem]
    split
    · exact ((((hO'.set _ ⟨by omega, by omega⟩).set _ ⟨by omega, by omega⟩)).set _
        ⟨by omega, by omega⟩).set _ ⟨by omega, by omega⟩
    · exact (((hO'.set _ ⟨by omega, by omega⟩).set _ ⟨by omega, by omega⟩)).set _
        ⟨by omega, by omega⟩
  have hsz' : P + 36 ≤ M'.size := by rw [hO'.1, hs]; omega
  have k1 := PosAt.set_usedSpace hpos' (G2.usedSpace - f2) hsz'
  have k2 := PosAt.set_aces k1 h4 (UInt8.ofNat (c' - 1)) (by simp; omega)
  have hb2 : M'.get! (P + 34) = G2.busyAces := hpos'.get_busyAces
  by_cases hk : (c' - 1) % 16 = 13
  · have hkL : (VALUE (UInt8.ofNat (c' - 1)) == 13) = true := by
      rw [beq_iff_eq, ← UInt8.toNat_inj, VALUE_toNat, UInt8.toNat_ofNat']; simp; omega
    simp only [hkL, if_true, Vector.setE, h4, dif_pos, EStateM.bind, set, EStateM.set,
      EStateM.pure, hsN, show (UInt32.ofNat s).toNat < 4 from hs4] at hm
    injection hm with hfk hs'
    subst hfk hs'
    have k3 := PosAt.set_kings k2 h4 (UInt8.ofNat (c' - 1)) (by simp; omega)
    have k4 := PosAt.set_busyAces k3 (G2.busyAces - 1 <<< UInt8.ofNat s) (by simp; omega)
    refine ⟨maMem M' P s c' f2.toNat, rfl, Calls.func (by rw [hmod]; decide) (moveAces_func hmod)
      (moveAces_type hmod) hrun, ?_, hO''⟩
    simp only [maMem, hk, if_true, hpos'.get_usedSpace, UInt8.ofNat_toNat,
      show P + s + 24 = P + 24 + s by omega, show P + s + 28 = P + 28 + s by omega]
    simp (disch := omega) only [ByteArray.get!_set!_ne, hb2]
    exact k4
  · have hkL : (VALUE (UInt8.ofNat (c' - 1)) == 13) = false := by
      rw [beq_eq_false_iff_ne, ne_eq, ← UInt8.toNat_inj, VALUE_toNat, UInt8.toNat_ofNat']; simp; omega
    simp only [hkL, Bool.false_eq_true, if_false, Vector.setE, h4, dif_pos, EStateM.bind, set,
      EStateM.set, EStateM.pure] at hm
    injection hm with hfk hs'
    subst hfk hs'
    have k4 := PosAt.set_busyAces k2 (G2.busyAces - 1 <<< UInt8.ofNat s) (by simp; omega)
    refine ⟨maMem M' P s c' f2.toNat, rfl, Calls.func (by rw [hmod]; decide) (moveAces_func hmod)
      (moveAces_type hmod) hrun, ?_, hO''⟩
    simp only [maMem, hk, if_false, hpos'.get_usedSpace, UInt8.ofNat_toNat,
      show P + s + 24 = P + 24 + s by omega]
    simp (disch := omega) only [ByteArray.get!_set!_ne, hb2]
    exact k4

end Seahaven.Webassembly.MoveAcesSim
