import Seahaven.Webassembly.GetDestSim

/-!
# `getMovable` and `move` refine their Lean counterparts
-/

namespace Seahaven.Webassembly.MoveSim

open Wasm Solver Layout Code Asm CleanupPileSim KingSpaceSim

/-- The locals of `getMovable`: `p shift fl to kop`. -/
def gml (P sh fl to : Nat) (kop : Val) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 sh), .i32 (BitVec.ofNat 32 fl),
   .i32 (BitVec.ofNat 32 to), kop]

theorem mv_val (x y : UInt8) (K : UInt16) (sh : UInt8) :
    (BitVec.ofNat 32 x.toNat ||| BitVec.ofNat 32 y.toNat &&&
      BitVec.ofNat 32 (K.toNat / 2 ^ (sh.toNat % 16))) =
      BitVec.ofNat 32 (x.toUInt16 ||| (y.toUInt16 &&& K >>> sh.toUInt16)).toNat := by
  have hx := x.toNat_lt; have hy := y.toNat_lt; have hK := K.toNat_lt
  have hd : K.toNat / 2 ^ (sh.toNat % 16) < 2 ^ 16 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hK
  have ha : y.toNat &&& K.toNat / 2 ^ (sh.toNat % 16) < 2 ^ 16 :=
    Nat.lt_of_le_of_lt Nat.and_le_right hd
  have ho : x.toNat ||| (y.toNat &&& K.toNat / 2 ^ (sh.toNat % 16)) < 2 ^ 16 :=
    Nat.or_lt_two_pow (by omega) ha
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, UInt16.toNat_or,
    UInt16.toNat_and, UInt16.toNat_shiftRight, UInt8.toNat_toUInt16, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show y.toNat < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show K.toNat / 2 ^ (sh.toNat % 16) < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show (x.toNat ||| (y.toNat &&& K.toNat / 2 ^ (sh.toNat % 16))) < 2 ^ 32 by omega)]

theorem getMovable_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fGetMovable - env.module.imports.length]? = some Code.getMovable.toFunc := by
  rw [hmod]; rfl

theorem getMovable_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.getMovable.toFunc.typeIdx]? =
      some ⟨[.i32, .i32, .i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem getMovable_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fGetMovable = some ⟨[.i32, .i32, .i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

/-- A `return` from the then-arm of an `if`. -/
theorem ret_then {σ} {env : Env σ} {thn els is : List Instr} {st : Store σ} {L : List Val}
    {v : BitVec 32} {st1 : Store σ} {L1 s1 : List Val} (hv : v ≠ 0)
    (h : Runs env thn ⟨st, L, []⟩ (.ret, ⟨st1, L1, s1⟩)) :
    Runs env (.if_ .empty thn els :: is) ⟨st, L, [.i32 v]⟩ (.ret, ⟨st1, L1, s1⟩) :=
  Runs.if_head_then (np := 0) (nr := 0) (sig := .ret) (s := []) (c1 := ⟨st1, L1, s1⟩) rfl rfl hv h
    (by simp [afterBlock])

/-- Skip an `if` without else-arm whose condition is false. -/
theorem skip_if {σ} {env : Env σ} {thn is : List Instr} {st : Store σ} {L : List Val} {r}
    (h : Runs env is ⟨st, L, []⟩ r) : Runs env (.if_ .empty thn [] :: is) ⟨st, L, [.i32 0]⟩ r :=
  Runs.if_head_else (np := 0) (nr := 0) (sig := .normal) (s := []) (c1 := ⟨st, L, []⟩) rfl rfl
    (Runs.nil _) (by simpa [afterBlock] using h)

/-- **`getMovable` refines `Solver.getMovable`**, in inversion style. -/
theorem getMovable_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (P : Nat) (ki : KingInfo) (sh fl to : UInt8) (hs : st.mem.size = memBytes)
    (htab : TablesAt st.mem) (hki : KIAt st.mem P ki) (hP : arenaAddr ≤ P)
    (hPs : P + 48 ≤ memBytes) (hsh16 : sh.toNat < 16) {mv : UInt16} {s' : Globals}
    (H : Solver.getMovable ki sh fl to g = .ok mv s') :
    s' = g ∧ Calls env fGetMovable [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 sh.toNat),
      .i32 (BitVec.ofNat 32 fl.toNat), .i32 (BitVec.ofNat 32 to.toNat)] st
      ([.i32 (BitVec.ofNat 32 mv.toNat)], st) := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 48 ≤ 2162688 := hPs
  have hs' : st.mem.size = 2162688 := hs
  have hfl := fl.toNat_lt; have hto := to.toNat_lt; have hsh := sh.toNat_lt
  have hl : Code.getMovable.toFunc.locals.map ValType.default = [.i32 (BitVec.ofNat 32 0)] := rfl
  have hcall : ∀ (sig : Signal) (kv v : Val),
      Runs env Code.getMovable.toFunc.body
        ⟨st, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 sh.toNat),
          .i32 (BitVec.ofNat 32 fl.toNat), .i32 (BitVec.ofNat 32 to.toNat)] ++
          Code.getMovable.toFunc.locals.map ValType.default, []⟩
        (sig, ⟨st, gml P sh.toNat fl.toNat to.toNat kv, [v]⟩) →
      Calls env fGetMovable [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 sh.toNat),
        .i32 (BitVec.ofNat 32 fl.toNat), .i32 (BitVec.ofNat 32 to.toNat)] st ([v], st) := by
    intro sig kv v h
    exact Calls.func (by rw [hmod]; decide) (getMovable_func hmod) (getMovable_type hmod) h
  unfold Solver.getMovable at H
  by_cases h5 : fl > 5
  · simp only [h5, if_true, pure, EStateM.pure] at H
    injection H with hmv hs2
    subst hmv hs2
    refine ⟨rfl, hcall .ret (.i32 0#32) _ ?_⟩
    rw [hl]
    simp only [FnDef.toFunc, Code.getMovable, asm, List.cons_append, List.nil_append, gml]
    iterate 3 hstep
    have h5' : 5 < fl.toNat := by rw [GT.gt, UInt8.lt_iff_toNat_lt] at h5; exact h5
    simp only [h5', decide_true, if_true]
    refine ret_then (v := 1#32) (by decide) ?_
    hstep
    exact Runs.cons_abrupt (RunsI.return_ _) (by simp)
  · have h5' : fl.toNat ≤ 5 := by
      rw [GT.gt, UInt8.lt_iff_toNat_lt] at h5; exact Nat.le_of_not_lt h5
    simp only [h5, if_false] at H
    have hidx : (fl - 1).toUInt32.toNat = (fl.toNat + 255) % 256 := by
      show (fl - 1).toNat = _; rw [UInt8.toNat_sub]; simp; omega
    have hpre : ∀ r, Runs env (Instr.local_get 3 :: Instr.i32_const (UInt32.ofNat 10) ::
          Instr.rel .i32 .lt_u :: Instr.if_ .empty [Instr.local_get 0, Instr.local_get 2,
            Instr.i32_const (UInt32.ofNat 1), Instr.binop .i32 .sub,
            Instr.binop .i32 .add, Instr.load .i32 .w8 false ⟨0, 36⟩,
            Instr.return_] [] :: Instr.local_get 3 :: Instr.i32_const (UInt32.ofNat 14) ::
          Instr.rel .i32 .lt_u :: Instr.if_ .empty [Instr.local_get 3, Instr.i32_const (UInt32.ofNat 10),
            Instr.binop .i32 .sub, Instr.i32_const (UInt32.ofNat 1), Instr.binop .i32 .shl,
            Instr.load .i32 .w16 false ⟨1, 1336⟩, Instr.local_get 1,
            Instr.binop .i32 .shr_u, Instr.local_set 4, Instr.local_get 0,
            Instr.local_get 2, Instr.binop .i32 .add, Instr.load .i32 .w8 false ⟨0, 36⟩,
            Instr.local_get 0, Instr.local_get 2, Instr.i32_const (UInt32.ofNat 1),
            Instr.binop .i32 .sub,
            Instr.binop .i32 .add, Instr.load .i32 .w8 false ⟨0, 36⟩, Instr.local_get 4,
            Instr.binop .i32 .and, Instr.binop .i32 .or, Instr.return_] [] ::
          Instr.local_get 0 :: Instr.local_get 2 :: Instr.binop .i32 .add ::
          Instr.load .i32 .w8 false ⟨0, 36⟩ :: [])
          ⟨st, gml P sh.toNat fl.toNat to.toNat (.i32 0#32), []⟩ r →
        Runs env Code.getMovable.toFunc.body ⟨st, [.i32 (BitVec.ofNat 32 P),
          .i32 (BitVec.ofNat 32 sh.toNat), .i32 (BitVec.ofNat 32 fl.toNat),
          .i32 (BitVec.ofNat 32 to.toNat)] ++ Code.getMovable.toFunc.locals.map ValType.default, []⟩ r := by
      intro r h
      rw [hl]
      simp only [FnDef.toFunc, Code.getMovable, asm, List.cons_append, List.nil_append]
      iterate 3 hstep
      simp only [show ¬ 5 < fl.toNat by omega, decide_false, Bool.false_eq_true, if_false]
      exact skip_if h
    by_cases h10 : to < 10
    · have h10' : to.toNat < 10 := by rw [UInt8.lt_iff_toNat_lt] at h10; exact h10
      simp only [h10, if_true, bind, EStateM.bind, Vector.getE, pure, EStateM.pure] at H
      by_cases hf0 : 1 ≤ fl.toNat
      · have hi : (fl - 1).toUInt32.toNat < 6 := by rw [hidx]; omega
        have hi' : (fl.toNat + 255) % 256 = fl.toNat - 1 := by omega
        simp only [getElem?_pos, hi, EStateM.pure] at H
        simp only [hidx, hi'] at H
        injection H with hmv hs2
        subst hmv hs2
        refine ⟨rfl, hcall .ret (.i32 0#32) _ (hpre _ ?_)⟩
        have hk := hki (fl.toNat - 1) (by omega)
        simp only [gml]
        iterate 3 hstep
        simp only [h10', decide_true, if_true]
        refine ret_then (v := 1#32) (by decide) ?_
        iterate 6 hstep [show P + (fl.toNat - 1) + 36 = P + 36 + (fl.toNat - 1) by omega, hk]
        exact Runs.cons_abrupt (RunsI.return_ _) (by simp)
      · have hi : ¬ (fl - 1).toUInt32.toNat < 6 := by rw [hidx]; omega
        rw [getElem?_neg ki.possibleKings _ hi] at H
        simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at H
    · have h10' : ¬ to.toNat < 10 := by rw [UInt8.lt_iff_toNat_lt] at h10; exact h10
      simp only [h10, if_false] at H
      have hfi : fl.toUInt32.toNat < 6 := by show fl.toNat < 6; omega
      have hkf := hki fl.toNat (by omega)
      by_cases h14 : to < 14
      · have h14' : to.toNat < 14 := by rw [UInt8.lt_iff_toNat_lt] at h14; exact h14
        have hti : (to - 10).toUInt32.toNat = to.toNat - 10 := by
          show (to - 10).toNat = _
          rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; show 10 ≤ to.toNat; omega)]; rfl
        have hti4 : (to - 10).toUInt32.toNat < 4 := by rw [hti]; omega
        simp only [h14, if_true, bind, EStateM.bind, Vector.getE, getElem?_pos, hti4, hfi,
          pure, EStateM.pure] at H
        by_cases hf0 : 1 ≤ fl.toNat
        · have hi : (fl - 1).toUInt32.toNat < 6 := by rw [hidx]; omega
          have hi' : (fl.toNat + 255) % 256 = fl.toNat - 1 := by omega
          simp only [getElem?_pos, hi, EStateM.pure] at H
          simp only [hidx, hi', hti] at H
          injection H with hmv hs2
          subst hmv hs2
          have hk1 := hki (fl.toNat - 1) (by omega)
          have hK : readLE st.mem ((to.toNat - 10) * 2 + 1336) 2 =
              (kingOnPileMap[to.toNat - 10]'(by omega)).toNat := by
            have := htab.kingOnPileMap (to.toNat - 10) (by omega)
            simp only [u16, kingOnPileMapAddr] at this
            rw [show (to.toNat - 10) * 2 + 1336 = 1336 + 2 * (to.toNat - 10) by omega]; exact this
          have hfl : fl.toUInt32.toNat = fl.toNat := rfl
          have hK16 : (kingOnPileMap[to.toNat - 10]'(by omega)).toNat < 65536 := UInt16.toNat_lt _
          refine ⟨rfl, hcall .ret (.i32 (BitVec.ofNat 32
            ((kingOnPileMap[to.toNat - 10]'(by omega)).toNat / 2 ^ sh.toNat))) _ (hpre _ ?_)⟩
          simp only [gml, hfl]
          iterate 3 hstep
          simp only [h10', decide_false, Bool.false_eq_true, if_false]
          refine skip_if ?_
          iterate 3 hstep
          simp only [h14', decide_true, if_true]
          refine ret_then (v := 1#32) (by decide) ?_
          iterate 22 hstep [hK, show P + fl.toNat + 36 = P + 36 + fl.toNat by omega, hkf,
            show P + (fl.toNat - 1) + 36 = P + 36 + (fl.toNat - 1) by omega, hk1]
          have hmv := mv_val ki.possibleKings[fl.toNat] ki.possibleKings[fl.toNat - 1]
            (kingOnPileMap[to.toNat - 10]'(by omega)) sh
          rw [Nat.mod_eq_of_lt hsh16] at hmv
          rw [hmv]
          exact Runs.cons_abrupt (RunsI.return_ _) (by simp)
        · have hi : ¬ (fl - 1).toUInt32.toNat < 6 := by rw [hidx]; omega
          rw [getElem?_neg ki.possibleKings _ hi] at H
          simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at H
      · have h14' : ¬ to.toNat < 14 := by rw [UInt8.lt_iff_toNat_lt] at h14; exact h14
        simp only [h14, if_false, bind, EStateM.bind, Vector.getE, getElem?_pos, hfi, pure,
          EStateM.pure] at H
        injection H with hmv hs2
        subst hmv hs2
        refine ⟨rfl, hcall .normal (.i32 0#32) _ (hpre _ ?_)⟩
        simp only [gml]
        iterate 3 hstep
        simp only [h10', decide_false, Bool.false_eq_true, if_false]
        refine skip_if ?_
        iterate 3 hstep
        simp only [h14', decide_false, Bool.false_eq_true, if_false]
        refine skip_if ?_
        iterate 4 hstep [show P + fl.toNat + 36 = P + 36 + fl.toNat by omega, hkf]
        exact Runs.nil _

end Seahaven.Webassembly.MoveSim