import Seahaven.Webassembly.KingSpaceSim

/-!
# `component` refines `Solver.computeComponentKingBits`

For one to three empty piles, the configurations of the previous block whose effective
`usedSpace` fits set a bit of `result`; the answer is `componentTable[offset + result]`.
-/

namespace Seahaven.Webassembly.ComponentSim

open Wasm Solver Layout Code Asm CleanupPileSim KingSpaceSim

/-- Body of the per-configuration loop (a copy of `ComponentKingBits.compBody`). -/
def cBody (info : ClosureInfo) (game : PosType) :
    Nat → UInt16 → EStateM Error Globals (ForInStep UInt16) :=
  fun i result => do
    let kingBitmap ← grlex2bits.getE (info.shiftValue + UInt8.ofNat i).toUInt32
    let u ← forIn (List.range 4) game.usedSpace.toInt32 (ksSpaceBody game kingBitmap)
    if u ≤ 4 then
      return .yield (result ||| ((1 : UInt16) <<< UInt16.ofNat i))
    else
      return .yield result

/-- Explicit-loop twin of `computeComponentKingBits`. -/
def cExplicit (game : PosType) : EStateM Error Globals UInt8 := do
  let emptyPiles := game.freePiles
  if emptyPiles ≥ 1 && emptyPiles ≤ 3 then
    let info ← closureInfos.getE (emptyPiles - 1).toUInt32
    let result ← forIn (List.range info.numBits.toNat) (0 : UInt16) (cBody info game)
    let entry ← componentTable.getE (info.offset.toUInt32 + result.toUInt32)
    return entry
  else
    return 0

theorem c_eq_explicit : computeComponentKingBits = cExplicit := rfl

theorem le_s_int32 (u : Int32) : Num.relop .le_s u.toBitVec 4#32 = decide (u ≤ 4) := by
  have h4 : (4#32 : BitVec 32).toInt = 4 := by decide
  have h4' : (4 : Int32).toInt = 4 := by decide
  have hu : u.toBitVec.toInt = u.toInt := rfl
  simp only [Num.relop, BitVec.sle, h4, hu]
  apply decide_eq_decide.2
  rw [Int32.le_iff_toInt_le, h4']

/-- The locals of `component`: `p e ci n i res shift`. -/
def cpl (P e ci n i res sh : Nat) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 e), .i32 (BitVec.ofNat 32 ci),
   .i32 (BitVec.ofNat 32 n), .i32 (BitVec.ofNat 32 i), .i32 (BitVec.ofNat 32 res),
   .i32 (BitVec.ofNat 32 sh)]

set_option maxRecDepth 100000 in
theorem shl16_all : ∀ i, i < 256 → ((1 : UInt16) <<< UInt16.ofNat i).toNat = 2 ^ (i % 16) := by
  decide

theorem or_bit16 (r : UInt16) (i : Nat) (hi : i < 256) :
    BitVec.ofNat 32 r.toNat ||| 1#32 <<< (i % 16) =
      BitVec.ofNat 32 (r ||| (1 : UInt16) <<< UInt16.ofNat i).toNat := by
  have hr := r.toNat_lt
  have hk : i % 16 < 16 := Nat.mod_lt _ (by decide)
  have hp : 2 ^ (i % 16) < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) hk
  have hor : r.toNat ||| 2 ^ (i % 16) < 2 ^ 16 := Nat.or_lt_two_pow hr hp
  have hsh : (1#32 : BitVec 32) <<< (i % 16) = BitVec.ofNat 32 (2 ^ (i % 16)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp only [Nat.one_mod, Nat.one_mul]
  rw [hsh, ofNat_or_ofNat (by omega) (by omega), UInt16.toNat_or, shl16_all i hi]

theorem or_bit16' (r : UInt16) (i : Nat) (hi : i < 16) :
    BitVec.ofNat 32 r.toNat ||| 1#32 <<< i =
      BitVec.ofNat 32 (r ||| (1 : UInt16) <<< UInt16.ofNat i).toNat := by
  have := or_bit16 r i (by omega)
  rwa [Nat.mod_eq_of_lt hi] at this

/-- Every `closureInfos` entry stays inside `grlex2bits` and has at most 8 bits. -/
theorem closureInfos_bits : ∀ j (h : j < 11),
    (closureInfos[j]'h).shiftValue.toNat + (closureInfos[j]'h).numBits.toNat ≤ 16 ∧
      (closureInfos[j]'h).numBits.toNat ≤ 8 := by
  decide

theorem kingSpace_call {σ} {env : Env σ} (hmod : env.module = solverModule) (st : Store σ)
    (game : PosType) (P : Nat) (kb : UInt8) (hs : st.mem.size = memBytes) (hP : arenaAddr ≤ P)
    (hPs : P + 36 ≤ memBytes) (hpos : PosAt st.mem P game) (sh n i res e ci : Nat) :
    RunsI env (.call fKingSpace) ⟨st, cpl P e ci n i res sh,
        [.i32 (BitVec.ofNat 32 kb.toNat), .i32 (BitVec.ofNat 32 P)]⟩
      (.normal, ⟨st, cpl P e ci n i res sh, [.i32 (ksSpace game kb).toBitVec]⟩) :=
  RunsI.call (c := ⟨st, cpl P e ci n i res sh,
    [.i32 (BitVec.ofNat 32 kb.toNat), .i32 (BitVec.ofNat 32 P)]⟩) (kingSpace_ftype hmod)
    (kingSpace_sim env hmod st game P kb hs hP hPs hpos)

/-- One configuration: set bit `i` of `result` when it fits. -/
theorem comp_iter {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (game : PosType) (P e ci n i sh : Nat) (r : UInt16) (kb : UInt8)
    (hs : st.mem.size = memBytes) (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes)
    (hpos : PosAt st.mem P game) (hi : i < n) (hn : n < 256) (hi16 : i < 16) (hshi : sh + i < 256)
    (hkb : st.mem.get! ((sh + i) % 256 + 1344) = kb) :
    Runs env compLoop ⟨st, cpl P e ci n i r.toNat sh, []⟩
      (.br 0, ⟨st, cpl P e ci n (i + 1)
        (if ksSpace game kb ≤ 4 then r ||| (1 : UInt16) <<< UInt16.ofNat i else r).toNat sh, []⟩) := by
  have hs' : st.mem.size = 2162688 := hs
  have hr := r.toNat_lt
  simp only [compLoop, cpl, asm]
  iterate 3 hstep
  simp only [show ¬ n ≤ i by omega, decide_false, Bool.false_eq_true, if_false]
  refine Runs.br_if_not rfl ?_
  rw [Nat.mod_eq_of_lt hshi] at hkb
  iterate 5 hstep
  rw [hkb]
  refine Runs.cons (kingSpace_call hmod st game P kb hs hP hPs hpos sh n i r.toNat e ci) ?_
  iterate 2 hstep
  rw [le_s_int32]
  by_cases hu : ksSpace game kb ≤ 4
  · simp only [hu, decide_true, if_true]
    refine Runs.if_then (c1 := ?c1) rfl (by decide) ?thn ?rest
    case thn =>
      iterate 6 hstep
      rw [or_bit16' r i hi16]
      exact Runs.nil _
    iterate 4 hstep
    exact Runs.br_head _
  · simp only [hu, decide_false, Bool.false_eq_true, if_false]
    refine Runs.if_else (c1 := ?c2) rfl ?els ?rest2
    case els => exact Runs.nil _
    iterate 4 hstep
    exact Runs.br_head _

theorem comp_exit {σ} (env : Env σ) (st : Store σ) (P e ci n i res sh : Nat) (hi : n ≤ i)
    (hn : n < 256) (hi' : i < 256) :
    Runs env compLoop ⟨st, cpl P e ci n i res sh, []⟩ (.br 1, ⟨st, cpl P e ci n i res sh, []⟩) := by
  simp only [compLoop, cpl, asm]
  iterate 3 hstep
  simp only [show n ≤ i by omega, decide_true, if_true]
  exact Runs.br_if_taken rfl (by decide)

/-- **The configuration loop**, in inversion style. -/
theorem comp_loop {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (game : PosType) (P : Nat) (info : ClosureInfo) (e ci : Nat)
    (hs : st.mem.size = memBytes) (htab : TablesAt st.mem) (hpos : PosAt st.mem P game)
    (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes)
    (hshnb : info.shiftValue.toNat + info.numBits.toNat ≤ 16) :
    ∀ k i (r rF : UInt16) (s' : Globals),
      i + k = info.numBits.toNat →
      forIn (List.range' i k) r (cBody info game) g = .ok rF s' →
      s' = g ∧ RunsI env (.loop .empty compLoop)
        ⟨st, cpl P e ci info.numBits.toNat i r.toNat info.shiftValue.toNat, []⟩
        (.br 0, ⟨st, cpl P e ci info.numBits.toNat info.numBits.toNat rF.toNat
          info.shiftValue.toNat, []⟩) := by
  intro k
  induction k with
  | zero =>
    intro i r rF s' hi H
    simp only [List.range'_zero, List.forIn_nil, pure, EStateM.pure] at H
    injection H with h1 h2
    subst h1 h2
    obtain rfl : i = info.numBits.toNat := by omega
    exact ⟨rfl, RunsI.of_eq (RunsI.loop_out (np := 0) (nr := 0) (k := 0) rfl
      (comp_exit env st P e ci _ _ _ _ (Nat.le_refl _) info.numBits.toNat_lt
        info.numBits.toNat_lt)) rfl⟩
  | succ k ih =>
    intro i r rF s' hi H
    have hi256 : i < 256 := by have := info.numBits.toNat_lt; omega
    rw [List.range'_succ, List.forIn_cons] at H
    have hidx : (info.shiftValue + UInt8.ofNat i).toUInt32.toNat =
        (info.shiftValue.toNat + i) % 256 := by
      show (info.shiftValue + UInt8.ofNat i).toNat = _
      rw [UInt8.toNat_add, UInt8.toNat_ofNat']; omega
    by_cases h16 : (info.shiftValue.toNat + i) % 256 < 16
    · have h16' : (info.shiftValue + UInt8.ofNat i).toUInt32.toNat < 16 := by rw [hidx]; exact h16
      have hkb : st.mem.get! ((info.shiftValue.toNat + i) % 256 + 1344) =
          grlex2bits[(info.shiftValue.toNat + i) % 256]'h16 := by
        have := htab.grlex2bits _ h16
        simp only [u8, readLE_one, grlex2bitsAddr] at this
        rw [show (info.shiftValue.toNat + i) % 256 + 1344 = 1344 + (info.shiftValue.toNat + i) % 256
          by omega]
        exact UInt8.toNat_inj.1 this
      have hit := comp_iter env hmod st game P e ci info.numBits.toNat i info.shiftValue.toNat r _
        hs hP hPs hpos (by omega) info.numBits.toNat_lt (by omega) (by omega) hkb
      simp only [cBody, bind, EStateM.bind, Vector.getE, getElem?_pos, h16', pure,
        EStateM.pure, spaceLoop_run] at H
      simp only [hidx] at H
      by_cases hu : ksSpace game (grlex2bits[(info.shiftValue.toNat + i) % 256]'h16) ≤ 4
      · simp only [hu, if_true] at H hit
        obtain ⟨h1, hrun⟩ := ih (i + 1) _ rF s' (by omega) H
        exact ⟨h1, RunsI.loop_again (np := 0) (nr := 0) rfl hit hrun⟩
      · simp only [hu, if_false] at H hit
        obtain ⟨h1, hrun⟩ := ih (i + 1) _ rF s' (by omega) H
        exact ⟨h1, RunsI.loop_again (np := 0) (nr := 0) rfl hit hrun⟩
    · have h16' : ¬ (info.shiftValue + UInt8.ofNat i).toUInt32.toNat < 16 := by
        rw [hidx]; exact h16
      simp only [cBody, bind, EStateM.bind, Vector.getE] at H
      rw [getElem?_neg grlex2bits (info.shiftValue + UInt8.ofNat i).toUInt32.toNat h16'] at H
      simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at H

theorem component_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fComponent - env.module.imports.length]? = some Code.component.toFunc := by
  rw [hmod]; rfl

theorem component_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.component.toFunc.typeIdx]? = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem component_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fComponent = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem andBool (a b : Bool) :
    ((if a = true then 1 else 0 : BitVec 32) &&& if b = true then 1 else 0) =
      if (a && b) = true then 1 else 0 := by
  cases a <;> cases b <;> decide

/-- **`component` refines `Solver.computeComponentKingBits`**, in inversion style. -/
theorem component_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (game : PosType) (P : Nat) (hs : st.mem.size = memBytes)
    (htab : TablesAt st.mem) (hpos : PosAt st.mem P game) (hP : arenaAddr ≤ P)
    (hPs : P + 36 ≤ memBytes) {comp : UInt8} {s' : Globals}
    (H : computeComponentKingBits game g = .ok comp s') :
    s' = g ∧ Calls env fComponent [.i32 (BitVec.ofNat 32 P)] st
      ([.i32 (BitVec.ofNat 32 comp.toNat)], st) := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 36 ≤ 2162688 := hPs
  have hs' : st.mem.size = 2162688 := hs
  have hfp := hpos.get_freePiles
  have hl : Code.component.toFunc.locals.map ValType.default =
      [.i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0),
       .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0)] := rfl
  rw [c_eq_explicit] at H
  by_cases he : game.freePiles ≥ 1 && game.freePiles ≤ 3
  · have he' : 1 ≤ game.freePiles.toNat ∧ game.freePiles.toNat ≤ 3 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at he
      exact ⟨he.1, he.2⟩
    have hci : (game.freePiles - 1).toUInt32.toNat = game.freePiles.toNat - 1 := by
      show (game.freePiles - 1).toNat = _
      rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; exact he'.1)]; rfl
    have hci11 : (game.freePiles - 1).toUInt32.toNat < 11 := by rw [hci]; omega
    simp only [cExplicit, he, if_true, bind, EStateM.bind, Vector.getE, getElem?_pos, hci11,
      pure, EStateM.pure] at H
    simp only [hci] at H
    generalize hinfo : closureInfos[game.freePiles.toNat - 1]'(by omega) = info at H
    obtain ⟨hsh, hnb, hof⟩ := htab.closureInfos (game.freePiles.toNat - 1) (by omega)
    rw [hinfo] at hsh hnb hof
    simp only [u8, readLE_one, closureInfosAddr] at hsh hnb hof
    generalize hW : forIn (List.range info.numBits.toNat) (0 : UInt16) (cBody info game) g = W at H
    cases W with
    | error e s => simp at H
    | ok rF g1 =>
    simp only at H
    rw [List.range_eq_range'] at hW
    obtain ⟨hg1, hloop⟩ := comp_loop env hmod st g game P info game.freePiles.toNat
      ((game.freePiles.toNat - 1) * 3) hs htab hpos hP hPs
      (by have := (closureInfos_bits (game.freePiles.toNat - 1) (by omega)).1
          rw [hinfo] at this; exact this) info.numBits.toNat 0 0 rF g1
      (by omega) hW
    subst hg1
    have hidx : (info.offset.toUInt32 + rF.toUInt32).toNat = info.offset.toNat + rF.toNat := by
      have := info.offset.toNat_lt; have := rF.toNat_lt
      rw [UInt32.toNat_add]; simp; omega
    by_cases h100 : info.offset.toNat + rF.toNat < 100
    · have h100' : (info.offset.toUInt32 + rF.toUInt32).toNat < 100 := by rw [hidx]; exact h100
      simp only [getElem?_pos, h100'] at H
      injection H with hc hs2
      subst hc hs2
      refine ⟨rfl, ?_⟩
      have hct := htab.componentTable _ h100
      simp only [u8, readLE_one, componentTableAddr] at hct
      have hbody : Runs env Code.component.toFunc.body
          ⟨st, [.i32 (BitVec.ofNat 32 P)] ++ Code.component.toFunc.locals.map ValType.default, []⟩
          (.normal, ⟨st, cpl P game.freePiles.toNat ((game.freePiles.toNat - 1) * 3)
            info.numBits.toNat info.numBits.toNat rF.toNat info.shiftValue.toNat,
            [.i32 (BitVec.ofNat 32 (componentTable[info.offset.toNat + rF.toNat]'h100).toNat)]⟩) := by
        rw [hl]
        simp only [FnDef.toFunc, Code.component, asm, List.cons_append, List.nil_append]
        iterate 3 hstep
        rw [hfp]
        iterate 7 hstep
        rw [andBool]
        simp only [show (decide (1 ≤ game.freePiles.toNat) && decide (game.freePiles.toNat ≤ 3)) = true
          by simp; omega, if_true]
        simp only [UInt16.toNat_zero] at hloop
        refine Runs.if_head_then (np := 0) (nr := 1) (sig := .normal) (s := [])
          (c1 := ⟨st, cpl P game.freePiles.toNat ((game.freePiles.toNat - 1) * 3)
            info.numBits.toNat info.numBits.toNat rF.toNat info.shiftValue.toNat,
            [.i32 (BitVec.ofNat 32 (componentTable[info.offset.toNat + rF.toNat]'h100).toNat)]⟩)
          rfl rfl (by decide) ?_ (Runs.nil _)
        have hsh' : st.mem.get! ((game.freePiles.toNat - 1) * 3 + 1040) = info.shiftValue := by
          rw [show (game.freePiles.toNat - 1) * 3 + 1040 = 1040 + 3 * (game.freePiles.toNat - 1)
            by omega]; exact UInt8.toNat_inj.1 hsh
        have hnb' : st.mem.get! ((game.freePiles.toNat - 1) * 3 + 1041) = info.numBits := by
          rw [show (game.freePiles.toNat - 1) * 3 + 1041 = 1040 + 3 * (game.freePiles.toNat - 1) + 1
            by omega]; exact UInt8.toNat_inj.1 hnb
        have hof' : st.mem.get! ((game.freePiles.toNat - 1) * 3 + 1042) = info.offset := by
          rw [show (game.freePiles.toNat - 1) * 3 + 1042 = 1040 + 3 * (game.freePiles.toNat - 1) + 2
            by omega]; exact UInt8.toNat_inj.1 hof
        have hct' : st.mem.get! (info.offset.toNat + rF.toNat + 1360) =
            componentTable[info.offset.toNat + rF.toNat]'h100 := by
          rw [show info.offset.toNat + rF.toNat + 1360 = 1360 + (info.offset.toNat + rF.toNat)
            by omega]; exact UInt8.toNat_inj.1 hct
        have hrF := rF.toNat_lt
        simp only [compThen, asm, List.take_zero]
        iterate 16 hstep [hsh', hnb']
        refine CleanupPileSim.block_loop hloop ?_
        iterate 5 hstep [hof', hct']
        exact Runs.nil _
      have hidxs : (info.offset.toUInt32 + rF.toUInt32).toNat = info.offset.toNat + rF.toNat := hidx
      simp only [hidxs]
      exact Calls.func (by rw [hmod]; decide) (component_func hmod) (component_type hmod) hbody
    · have h100' : ¬ (info.offset.toUInt32 + rF.toUInt32).toNat < 100 := by rw [hidx]; exact h100
      rw [getElem?_neg componentTable _ h100'] at H
      simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at H
  · simp only [cExplicit, he, Bool.false_eq_true, if_false, pure, EStateM.pure] at H
    injection H with hc hs2
    subst hc hs2
    refine ⟨rfl, ?_⟩
    have he' : ¬ (1 ≤ game.freePiles.toNat ∧ game.freePiles.toNat ≤ 3) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at he
      exact fun h => he ⟨h.1, h.2⟩
    have hbody : Runs env Code.component.toFunc.body
        ⟨st, [.i32 (BitVec.ofNat 32 P)] ++ Code.component.toFunc.locals.map ValType.default, []⟩
        (.normal, ⟨st, cpl P game.freePiles.toNat 0 0 0 0 0, [.i32 (BitVec.ofNat 32 0)]⟩) := by
      rw [hl]
      simp only [FnDef.toFunc, Code.component, asm, List.cons_append, List.nil_append]
      iterate 3 hstep
      rw [hfp]
      iterate 7 hstep
      rw [andBool]
      have hf : (decide (1 ≤ game.freePiles.toNat) && decide (game.freePiles.toNat ≤ 3)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hf, Bool.false_eq_true, if_false]
      exact Runs.if_head_else (np := 0) (nr := 1) (sig := .normal) (s := [])
        (c1 := ⟨st, cpl P game.freePiles.toNat 0 0 0 0 0, [.i32 (BitVec.ofNat 32 0)]⟩) rfl rfl
        (by hstep; exact Runs.nil _) (Runs.nil _)
    exact Calls.func (by rw [hmod]; decide) (component_func hmod) (component_type hmod) hbody

end Seahaven.Webassembly.ComponentSim