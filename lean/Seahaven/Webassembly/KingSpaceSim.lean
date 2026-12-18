import Seahaven.Webassembly.MoveAcesSim

/-!
# `kingSpace`, `computeKingSpaces` and `component`

`kingSpace p bitmap` computes the effective `usedSpace` of a king configuration: the closed
form `ksSpace` (four `ksStep`s), a copy of `effSpace` from `ComputeKingSpaces.lean`.  An
`Int32` value `u` is held by the wasm as `u.toBitVec`: Lean's `Int32` arithmetic is `i32`
arithmetic.
-/

namespace Seahaven.Webassembly.KingSpaceSim

open Wasm Solver Layout Code Asm CleanupPileSim

/-- One step of the refund fold (a copy of `effStep`). -/
def ksStep (game : PosType) (kb : UInt8) (suit : Fin 4) (u : Int32) : Int32 :=
  if kb &&& ((1 : UInt8) <<< UInt8.ofNat suit.val) == 0 then
    u - Int32.ofNat (13 - (VALUE (game.kings.get suit)).toNat)
  else u

/-- The effective `usedSpace` of configuration `kb` (a copy of `effSpace`). -/
def ksSpace (game : PosType) (kb : UInt8) : Int32 :=
  ksStep game kb 3 (ksStep game kb 2 (ksStep game kb 1 (ksStep game kb 0 game.usedSpace.toInt32)))

/-- The locals of `kingSpace`: `p bm us suit v`. -/
def kl (P kb : Nat) (u : BitVec 32) (j : Nat) (v : Val) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 kb), .i32 u, .i32 (BitVec.ofNat 32 j), v]

set_option maxRecDepth 100000 in
theorem bit_test_all : ∀ n, n < 256 → ∀ j, j < 4 →
    (BitVec.ofNat 32 n &&& 1#32 <<< j == 0) = (UInt8.ofNat n &&& (1 : UInt8) <<< UInt8.ofNat j == 0) := by
  decide

theorem toBitVec_sub_ofNat (u : Int32) (r : Nat) :
    (u - Int32.ofNat r).toBitVec = u.toBitVec - BitVec.ofNat 32 r := by
  rw [Int32.toBitVec_sub]; congr 1

theorem refund_eq (v : Nat) (hv : v < 256) :
    (if decide (v ≤ 13) = true then Val.i32 (13#32 - BitVec.ofNat 32 v) else Val.i32 0#32) =
      Val.i32 (BitVec.ofNat 32 (13 - v)) := by
  by_cases h : v ≤ 13
  · simp only [h, decide_true, if_true]; congr 1
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [show 13 - v = 0 by omega]

/-- One suit of the refund fold. -/
theorem ks_iter {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P : Nat) (game : PosType)
    (kb : UInt8) (u : Int32) (j : Fin 4) (v : Val) (hs : M.size = 2162688) (hP : 2098816 ≤ P)
    (hPs : P + 36 ≤ 2162688) (hpos : PosAt M P game) :
    ∃ v', Runs env ksSuit ⟨{ st with mem := M }, kl P kb.toNat u.toBitVec j.val v, []⟩
      (if j.val + 1 < 4 then .br 0 else .normal,
        ⟨{ st with mem := M }, kl P kb.toNat (ksStep game kb j u).toBitVec (j.val + 1) v', []⟩) := by
  have hj := j.isLt
  have hbt := bit_test_all kb.toNat kb.toNat_lt j.val hj
  rw [UInt8.ofNat_toNat] at hbt
  have hk : (M.get! (P + j.val + 28)).toNat % 16 = (VALUE (game.kings.get j)).toNat := by
    rw [VALUE_toNat, show P + j.val + 28 = P + 28 + j.val by omega, hpos.get_kings hj]; rfl
  by_cases hc : (kb &&& (1 : UInt8) <<< UInt8.ofNat j.val == 0) = true
  · refine ⟨.i32 (BitVec.ofNat 32 (VALUE (game.kings.get j)).toNat), ?_⟩
    simp only [ksSuit, kl, asm]
    iterate 6 hstep
    rw [hbt]
    simp only [hc, if_true]
    refine Runs.if_then (c1 := ?c1) rfl (by decide) ?thn ?rest
    case thn =>
      iterate 7 hstep
      rw [hk]
      have hv := (VALUE (game.kings.get j)).toNat_lt
      iterate 9 hstep
      rw [refund_eq _ hv]
      iterate 2 hstep
      exact Runs.nil _
    simp only [ksStep, hc, if_true]
    rw [toBitVec_sub_ofNat]
    iterate 6 hstep
    by_cases hj1 : j.val + 1 < 4
    · simp only [hj1, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
    · simp only [hj1, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)
  · refine ⟨v, ?_⟩
    simp only [ksSuit, kl, asm]
    iterate 6 hstep
    rw [hbt]
    simp only [hc, Bool.false_eq_true, if_false]
    refine Runs.if_else (c1 := ?c2) rfl ?els2 ?rest2
    case els2 => exact Runs.nil _
    simp only [ksStep, hc, Bool.false_eq_true, if_false]
    iterate 6 hstep
    by_cases hj1 : j.val + 1 < 4
    · simp only [hj1, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
    · simp only [hj1, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)

theorem u8_toInt32_toBitVec (x : UInt8) : x.toInt32.toBitVec = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [UInt8.toInt32]

theorem kingSpace_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fKingSpace - env.module.imports.length]? = some Code.kingSpace.toFunc := by
  rw [hmod]; rfl

theorem kingSpace_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.kingSpace.toFunc.typeIdx]? = some ⟨[.i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem kingSpace_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fKingSpace = some ⟨[.i32, .i32], [.i32]⟩ := by
  rw [hmod]; rfl

/-- **`kingSpace` computes `ksSpace`**, the effective `usedSpace` of configuration `kb`. -/
theorem kingSpace_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (game : PosType) (P : Nat) (kb : UInt8) (hs : st.mem.size = memBytes) (hP : arenaAddr ≤ P)
    (hPs : P + 36 ≤ memBytes) (hpos : PosAt st.mem P game) :
    Calls env fKingSpace [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 kb.toNat)] st
      ([.i32 (ksSpace game kb).toBitVec], st) := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 36 ≤ 2162688 := hPs
  have hs' : st.mem.size = 2162688 := hs
  have hu0 : BitVec.ofNat 32 (st.mem.get! (P + 32)).toNat = game.usedSpace.toInt32.toBitVec := by
    rw [hpos.get_usedSpace, u8_toInt32_toBitVec]
  obtain ⟨v1, h0⟩ := ks_iter env st st.mem P game kb game.usedSpace.toInt32 0 (.i32 (BitVec.ofNat 32 0))
    hs' hP' hPs' hpos
  obtain ⟨v2, h1⟩ := ks_iter env st st.mem P game kb (ksStep game kb 0 game.usedSpace.toInt32) 1 v1
    hs' hP' hPs' hpos
  obtain ⟨v3, h2⟩ := ks_iter env st st.mem P game kb
    (ksStep game kb 1 (ksStep game kb 0 game.usedSpace.toInt32)) 2 v2 hs' hP' hPs' hpos
  obtain ⟨v4, h3⟩ := ks_iter env st st.mem P game kb
    (ksStep game kb 2 (ksStep game kb 1 (ksStep game kb 0 game.usedSpace.toInt32))) 3 v3
    hs' hP' hPs' hpos
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : Nat) = 3 from rfl,
    Nat.reduceAdd, Nat.reduceLT, if_true, if_false, show ¬ (4 < 4) from by decide] at h0 h1 h2 h3
  have e3 := RunsI.loop_exit (env := env) (np := 0) (nr := 0) (bt := .empty)
    (c := ⟨{ st with mem := st.mem }, kl P kb.toNat
      (ksStep game kb 2 (ksStep game kb 1 (ksStep game kb 0 game.usedSpace.toInt32))).toBitVec 3 v3,
      []⟩) rfl h3
  have e2 := RunsI.loop_again (env := env) (np := 0) (nr := 0) (bt := .empty)
    (c := ⟨{ st with mem := st.mem }, kl P kb.toNat
      (ksStep game kb 1 (ksStep game kb 0 game.usedSpace.toInt32)).toBitVec 2 v2, []⟩) rfl h2 e3
  have e1 := RunsI.loop_again (env := env) (np := 0) (nr := 0) (bt := .empty)
    (c := ⟨{ st with mem := st.mem }, kl P kb.toNat
      (ksStep game kb 0 game.usedSpace.toInt32).toBitVec 1 v1, []⟩) rfl h1 e2
  have hloop := RunsI.loop_again (env := env) (np := 0) (nr := 0) (bt := .empty)
    (c := ⟨{ st with mem := st.mem }, kl P kb.toNat game.usedSpace.toInt32.toBitVec 0
      (.i32 (BitVec.ofNat 32 0)), []⟩) rfl h0 e1
  have hl : Code.kingSpace.toFunc.locals.map ValType.default =
      [.i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0)] := rfl
  have hbody : Runs env Code.kingSpace.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 kb.toNat)] ++
        Code.kingSpace.toFunc.locals.map ValType.default, []⟩
      (.normal, ⟨{ st with mem := st.mem }, kl P kb.toNat (ksSpace game kb).toBitVec 4 v4,
        [.i32 (ksSpace game kb).toBitVec]⟩) := by
    rw [hl]
    simp only [FnDef.toFunc, Code.kingSpace, asm, List.cons_append, List.nil_append]
    iterate 5 hstep
    rw [hu0]
    refine Runs.cons (c1 := ⟨{ st with mem := st.mem }, kl P kb.toNat (ksSpace game kb).toBitVec 4 v4, []⟩)
      ?_ ?_
    · exact hloop
    · simp only [kl]; hstep; exact Runs.nil _
  exact Calls.func (by rw [hmod]; decide) (kingSpace_func hmod) (kingSpace_type hmod) hbody

/-! ## `computeKingSpaces`

Copies of the loop bodies of `ComputeKingSpaces.lean` (mathlib-based), so that this file
stays core-only. -/

theorem estatem_result_eta {ε σ α : Type} (r : EStateM.Result ε σ α) :
    (match r with
      | .ok a s => EStateM.Result.ok a s
      | .error e s => EStateM.Result.error e s) = r := by
  cases r <;> rfl

theorem estatem_bind_pure {ε σ α : Type} (x : EStateM ε σ α) :
    (x >>= fun r => pure r) = x := by
  funext s
  simp only [bind, EStateM.bind]
  exact estatem_result_eta (x s)

/-- Body of the refund fold. -/
def ksSpaceBody (game : PosType) (kb : UInt8) :
    Nat → Int32 → EStateM Error Globals (ForInStep Int32) :=
  fun suit u => do
    if kb &&& ((1 : UInt8) <<< UInt8.ofNat suit) == 0 then
      let k ← game.kings.getE (UInt32.ofNat suit)
      return .yield (u - Int32.ofNat (13 - (VALUE k).toNat))
    else
      return .yield u

/-- Body of the bit-setting `while` loop. -/
def ksBitBody (bit : UInt8) :
    Unit → KingInfo × Int32 → EStateM Error Globals (ForInStep (KingInfo × Int32)) :=
  fun _ r =>
    have kingInfo := r.fst
    have usedSpace := r.snd
    do
      if usedSpace ≤ 4 then
        let idx := ((4 : Int32) - usedSpace).toUInt32
        let old ← kingInfo.possibleKings.getE idx
        let newPK ← kingInfo.possibleKings.setE idx (old ||| bit)
        have kingInfo : KingInfo := { possibleKings := newPK }
        have usedSpace : Int32 := usedSpace + 1
        return .yield (kingInfo, usedSpace)
      else
        return .done (kingInfo, usedSpace)

/-- Body of the outer per-configuration loop. -/
def ksBlockBody (shiftValue : UInt8) (game : PosType) :
    Nat → KingInfo → EStateM Error Globals (ForInStep KingInfo) :=
  fun i ki => do
    let kingBitmap ← grlex2bits.getE (shiftValue + UInt8.ofNat i).toUInt32
    let u ← forIn (List.range 4) game.usedSpace.toInt32 (ksSpaceBody game kingBitmap)
    let bit : UInt8 := (1 : UInt8) <<< UInt8.ofNat i
    let r ← Lean.Loop.forIn Lean.Loop.mk ((ki, u) : KingInfo × Int32) (ksBitBody bit)
    return .yield r.fst

/-- Explicit-loop twin of `computeKingSpaces`. -/
def ksExplicit (shiftValue numBits : UInt8) (game : PosType) :
    EStateM Error Globals KingInfo := do
  let ki : KingInfo := { possibleKings := mkVector 6 0 }
  let ki ← forIn (List.range numBits.toNat) ki (ksBlockBody shiftValue game)
  return ki

theorem ks_eq_explicit : Solver.computeKingSpaces = ksExplicit := by
  unfold Solver.computeKingSpaces
  simp only [estatem_bind_pure]
  funext shiftValue numBits game
  rfl

theorem spaceLoop_run (game : PosType) (kb : UInt8) (s : Globals) :
    forIn (List.range 4) game.usedSpace.toInt32 (ksSpaceBody game kb) s = .ok (ksSpace game kb) s := by
  have h4 : List.range 4 = [0, 1, 2, 3] := rfl
  have k0 : game.kings[0]? = some (game.kings.get 0) := rfl
  have k1 : game.kings[1]? = some (game.kings.get 1) := rfl
  have k2 : game.kings[2]? = some (game.kings.get 2) := rfl
  have k3 : game.kings[3]? = some (game.kings.get 3) := rfl
  rw [h4]
  by_cases h0 : (kb &&& ((1 : UInt8) <<< UInt8.ofNat 0) == 0) = true <;>
    by_cases h1 : (kb &&& ((1 : UInt8) <<< UInt8.ofNat 1) == 0) = true <;>
      by_cases h2 : (kb &&& ((1 : UInt8) <<< UInt8.ofNat 2) == 0) = true <;>
        by_cases h3 : (kb &&& ((1 : UInt8) <<< UInt8.ofNat 3) == 0) = true <;>
          simp only [List.forIn_cons, List.forIn_nil, ksSpaceBody, ksSpace, ksStep,
            bind, EStateM.bind, pure, EStateM.pure, Vector.getE,
            show ((0 : Fin 4)).val = 0 from rfl, show ((1 : Fin 4)).val = 1 from rfl,
            show ((2 : Fin 4)).val = 2 from rfl, show ((3 : Fin 4)).val = 3 from rfl,
            show ((UInt32.ofNat 0).toNat = 0) from rfl,
            show ((UInt32.ofNat 1).toNat = 1) from rfl,
            show ((UInt32.ofNat 2).toNat = 2) from rfl,
            show ((UInt32.ofNat 3).toNat = 3) from rfl,
            k0, k1, k2, k3,
            h0, h1, h2, h3, Bool.false_eq_true, reduceIte]

/-- The bytes `P + 36 ..< P + 42` hold `possibleKings`. -/
def KIAt (M : ByteArray) (P : Nat) (ki : KingInfo) : Prop :=
  ∀ c (h : c < 6), M.get! (P + 36 + c) = ki.possibleKings[c]

/-- `M'` differs from `M` at most in the `possibleKings` bytes at `P + 36`. -/
def OutsideKI (P : Nat) (M M' : ByteArray) : Prop :=
  M'.size = M.size ∧ ∀ a, a < P + 36 ∨ P + 42 ≤ a → M'.get! a = M.get! a

/-- The locals of `computeKingSpaces`: `p shift n i us bit`. -/
def cl6 (P sh nb i : Nat) (u : BitVec 32) (bit : Nat) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 sh), .i32 (BitVec.ofNat 32 nb),
   .i32 (BitVec.ofNat 32 i), .i32 u, .i32 (BitVec.ofNat 32 bit)]

theorem gt_s_int32 (u : Int32) :
    Num.relop .gt_s u.toBitVec 4#32 = decide (¬ u ≤ 4) := by
  have h4 : (4#32 : BitVec 32).toInt = 4 := by decide
  have h4' : (4 : Int32).toInt = 4 := by decide
  have hu : u.toBitVec.toInt = u.toInt := rfl
  simp only [Num.relop, BitVec.slt, h4, hu]
  apply decide_eq_decide.2
  rw [Int32.not_le, Int32.lt_iff_toInt_lt, h4']

theorem sub4 (u : Int32) (h1 : -1 ≤ u.toInt) (h2 : u.toInt ≤ 4) :
    4#32 - u.toBitVec = BitVec.ofNat 32 (4 - u.toInt).toNat ∧
      ((4 : Int32) - u).toUInt32.toNat = (4 - u.toInt).toNat ∧
      (u + 1).toBitVec = u.toBitVec + 1#32 ∧ (u + 1).toInt = u.toInt + 1 := by
  obtain ⟨z, hz1, hz2, rfl⟩ : ∃ z : Int, -1 ≤ z ∧ z ≤ 4 ∧ u = Int32.ofInt z :=
    ⟨u.toInt, h1, h2, (Int32.ofInt_toInt u).symm⟩
  rcases (show z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem u8_or (x b : UInt8) : UInt8.ofNat ((x.toNat ||| b.toNat) % 4294967296) = x ||| b := by
  apply UInt8.toNat_inj.1
  have h : x.toNat ||| b.toNat < 256 := Nat.or_lt_two_pow (n := 8) x.toNat_lt b.toNat_lt
  rw [UInt8.toNat_ofNat', UInt8.toNat_or]; omega

/-- The memory after one `possibleKings[c] |= bit`. -/
def orMem (M : ByteArray) (P c : Nat) (b : UInt8) : ByteArray :=
  M.set! (P + c + 36) (M.get! (P + c + 36) ||| b)

theorem bits_iter {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P sh nb i : Nat) (u : Int32)
    (b : UInt8) (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 48 ≤ 2162688)
    (h1 : -1 ≤ u.toInt) (h2 : u.toInt ≤ 4) :
    Runs env cksBits ⟨{ st with mem := M }, cl6 P sh nb i u.toBitVec b.toNat, []⟩
      (.br 0, ⟨{ st with mem := orMem M P (4 - u.toInt).toNat b },
        cl6 P sh nb i (u + 1).toBitVec b.toNat, []⟩) := by
  obtain ⟨e1, -, e3, -⟩ := sub4 u h1 h2
  have hc : (4 - u.toInt).toNat < 6 := by omega
  have hle : u ≤ 4 := by rw [Int32.le_iff_toInt_le]; exact (show u.toInt ≤ (4 : Int32).toInt by
    rw [show (4 : Int32).toInt = 4 by decide]; exact h2)
  simp only [cksBits, cl6, asm, orMem]
  iterate 3 hstep
  rw [gt_s_int32]
  simp only [hle, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
  refine Runs.br_if_not rfl ?_
  iterate 4 hstep
  rw [e1]
  iterate 5 hstep
  rw [e1]
  iterate 8 hstep
  rw [u8_or, ← e3]
  hstep
  exact Runs.br_head _

theorem bits_exit {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P sh nb i : Nat) (u : Int32)
    (b : Nat) (hgt : ¬ u ≤ 4) :
    Runs env cksBits ⟨{ st with mem := M }, cl6 P sh nb i u.toBitVec b, []⟩
      (.br 1, ⟨{ st with mem := M }, cl6 P sh nb i u.toBitVec b, []⟩) := by
  simp only [cksBits, cl6, asm]
  iterate 3 hstep
  rw [gt_s_int32]
  simp only [hgt, not_false_eq_true, decide_true, if_true]
  exact Runs.br_if_taken rfl (by decide)

/-- Below `-1`, the index `4 - u` is past the end of `possibleKings`. -/
theorem idx_big (u : Int32) (h : u.toInt < -1) : 6 ≤ ((4 : Int32) - u).toUInt32.toNat := by
  have hu : u.toInt = u.toBitVec.toInt := rfl
  have hlt := u.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_cond] at hu
  show 6 ≤ ((4 : Int32) - u).toBitVec.toNat
  rw [Int32.toBitVec_sub, BitVec.toNat_sub, show (4 : Int32).toBitVec.toNat = 4 by decide]
  split at hu <;> omega

theorem KIAt.or {M : ByteArray} {P c : Nat} {ki : KingInfo} (h : KIAt M P ki) (hc : c < 6)
    (b : UInt8) (hsz : P + 42 ≤ M.size) :
    KIAt (orMem M P c b) P ⟨ki.possibleKings.set c (ki.possibleKings[c] ||| b) hc⟩ := by
  intro j hj
  simp only [orMem]
  by_cases hjc : j = c
  · subst hjc
    rw [show P + j + 36 = P + 36 + j by omega, ByteArray.get!_set!_same _ _ _ (by omega), h j hj]
    simp
  · rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), h j hj]
    simp [Ne.symm hjc]

theorem OutsideKI.or {M0 M : ByteArray} {P : Nat} (h : OutsideKI P M0 M) {c : Nat} (hc : c < 6)
    (b : UInt8) : OutsideKI P M0 (orMem M P c b) :=
  ⟨by simp [orMem, h.1], fun a ha => by
    simp only [orMem]; rw [ByteArray.get!_set!_ne _ _ _ _ (by omega)]; exact h.2 a ha⟩

/-- **The bit-setting loop**, in inversion style, by induction on a bound of `5 - u`. -/
theorem bits_loop {σ} (env : Env σ) (st : Store σ) (g : Globals) (P sh nb i : Nat) (b : UInt8)
    (M0 : ByteArray) (hs0 : M0.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 48 ≤ 2162688) :
    ∀ n (ki : KingInfo) (u : Int32) (M : ByteArray) (r : KingInfo × Int32) (s' : Globals),
      (5 - u.toInt).toNat < n → KIAt M P ki → OutsideKI P M0 M →
      Lean.Loop.forIn Lean.Loop.mk ((ki, u) : KingInfo × Int32) (ksBitBody b) g = .ok r s' →
      ∃ M', s' = g ∧ KIAt M' P r.1 ∧ OutsideKI P M0 M' ∧
        RunsI env (.loop .empty cksBits) ⟨{ st with mem := M }, cl6 P sh nb i u.toBitVec b.toNat, []⟩
          (.br 0, ⟨{ st with mem := M' }, cl6 P sh nb i r.2.toBitVec b.toNat, []⟩) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ hn; omega
  | succ n ih =>
    intro ki u M r s' hn hki hO H
    have hs : M.size = 2162688 := by rw [hO.1, hs0]
    rw [Lean.Loop.forIn_eq_of_monadTail] at H
    by_cases hle : u ≤ 4
    · have h2 : u.toInt ≤ 4 := by
        have := Int32.le_iff_toInt_le.1 hle; rwa [show (4 : Int32).toInt = 4 by decide] at this
      by_cases h1 : -1 ≤ u.toInt
      · obtain ⟨-, e2, -, e4⟩ := sub4 u h1 h2
        have hc : (4 - u.toInt).toNat < 6 := by omega
        have hc' : ((4 : Int32) - u).toUInt32.toNat < 6 := by rw [e2]; exact hc
        simp only [ksBitBody, hle, if_true, bind, EStateM.bind, Vector.getE, Vector.setE,
          getElem?_pos, hc', dif_pos, pure, EStateM.pure] at H
        simp only [e2] at H
        obtain ⟨M', h1', h2', h3', hrun⟩ := ih _ (u + 1) (orMem M P (4 - u.toInt).toNat b) r s'
          (by rw [e4]; omega) (KIAt.or hki hc b (by omega)) (hO.or hc b) H
        exact ⟨M', h1', h2', h3', RunsI.loop_again (np := 0) (nr := 0) rfl
          (bits_iter env st M P sh nb i u b hs hP hPs h1 h2) hrun⟩
      · have hbig := idx_big u (by omega)
        simp only [ksBitBody, hle, if_true, bind, EStateM.bind, Vector.getE] at H
        rw [getElem?_neg ki.possibleKings ((4 : Int32) - u).toUInt32.toNat (by omega)] at H
        simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at H
    · simp only [ksBitBody, hle, if_false, pure] at H
      injection H with hr hs'
      subst hr hs'
      exact ⟨M, rfl, hki, hO, RunsI.of_eq (RunsI.loop_out (np := 0) (nr := 0) (k := 0) rfl
        (bits_exit env st M P sh nb i u b.toNat hle)) rfl⟩

set_option maxRecDepth 100000 in
theorem bit_all : ∀ i, i < 8 →
    1#32 <<< i = BitVec.ofNat 32 ((1 : UInt8) <<< UInt8.ofNat i).toNat := by
  decide

/-- One king configuration, given the `kingSpace` call and the run of the bit loop. -/
theorem outer_iter {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (M M' : ByteArray) (P sh nb i : Nat) (kb : UInt8) (game : PosType) (uF : Int32)
    (x4 : BitVec 32) (x5 : Nat)
    (hs : M.size = 2162688) (hi : i < nb)
    (hnb : nb < 256) (hi8 : i < 8) (hshi : sh + i < 256)
    (hkb : M.get! ((sh + i) % 256 + 1344) = kb)
    (hks : Calls env fKingSpace [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 kb.toNat)]
      { st with mem := M } ([.i32 (ksSpace game kb).toBitVec], { st with mem := M }))
    (hbits : RunsI env (.loop .empty cksBits)
      ⟨{ st with mem := M }, cl6 P sh nb i (ksSpace game kb).toBitVec
        ((1 : UInt8) <<< UInt8.ofNat i).toNat, []⟩
      (.br 0, ⟨{ st with mem := M' }, cl6 P sh nb i uF.toBitVec
        ((1 : UInt8) <<< UInt8.ofNat i).toNat, []⟩)) :
    Runs env cksOuter ⟨{ st with mem := M }, cl6 P sh nb i x4 x5, []⟩
      (.br 0, ⟨{ st with mem := M' }, cl6 P sh nb (i + 1) uF.toBitVec
        ((1 : UInt8) <<< UInt8.ofNat i).toNat, []⟩) := by
  simp only [cksOuter, cl6, asm]
  iterate 3 hstep
  simp only [show ¬ nb ≤ i by omega, decide_false, Bool.false_eq_true, if_false]
  refine Runs.br_if_not rfl ?_
  rw [Nat.mod_eq_of_lt hshi] at hkb
  iterate 5 hstep
  rw [hkb]
  refine Runs.cons (RunsI.call (kingSpace_ftype hmod) hks) ?_
  simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.length_cons, List.length_nil]
  iterate 5 hstep
  rw [bit_all i hi8]
  refine CleanupPileSim.block_loop hbits ?_
  iterate 4 hstep
  exact Runs.br_head _

theorem outer_exit {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P sh nb i : Nat)
    (x4 : BitVec 32) (x5 : Nat) (hi : nb ≤ i) (hnb : nb < 256) (hi' : i < 256) :
    Runs env cksOuter ⟨{ st with mem := M }, cl6 P sh nb i x4 x5, []⟩
      (.br 1, ⟨{ st with mem := M }, cl6 P sh nb i x4 x5, []⟩) := by
  simp only [cksOuter, cl6, asm]
  iterate 3 hstep
  simp only [show nb ≤ i by omega, decide_true, if_true]
  exact Runs.br_if_taken rfl (by decide)

theorem memBytes_eq : memBytes = 2162688 := rfl

theorem OutsideKI.tables {M0 M : ByteArray} {P : Nat} (h : OutsideKI P M0 M) (ht : TablesAt M0)
    (hP : 2098816 ≤ P) : TablesAt M :=
  ht.congr fun a ha => h.2 a (by simp [hashmapAddr] at ha; omega)

theorem OutsideKI.pos {M0 M : ByteArray} {P : Nat} {game : PosType} (h : OutsideKI P M0 M)
    (hp : PosAt M0 P game) : PosAt M P game :=
  hp.congr fun a _ ha => h.2 a (by omega)

theorem OutsideKI.trans {M0 M M' : ByteArray} {P : Nat} (h1 : OutsideKI P M0 M)
    (h2 : OutsideKI P M M') : OutsideKI P M0 M' :=
  ⟨h2.1.trans h1.1, fun a ha => (h2.2 a ha).trans (h1.2 a ha)⟩

/-- **The outer loop of `computeKingSpaces`**, in inversion style, by induction on the number
of configurations left. -/
theorem outer_loop {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (game : PosType) (P : Nat) (sh nb : UInt8) (M0 : ByteArray)
    (hshnb : sh.toNat + nb.toNat ≤ 16) (hnb8 : nb.toNat ≤ 8)
    (hs0 : M0.size = 2162688) (htab0 : TablesAt M0) (hpos0 : PosAt M0 P game)
    (hP : 2098816 ≤ P) (hPs : P + 48 ≤ 2162688) :
    ∀ k i (ki : KingInfo) (M : ByteArray) (x4 : BitVec 32) (x5 : Nat) (kiF : KingInfo)
      (s' : Globals),
      i + k = nb.toNat → KIAt M P ki → OutsideKI P M0 M →
      forIn (List.range' i k) ki (ksBlockBody sh game) g = .ok kiF s' →
      ∃ M' y4 y5, s' = g ∧ KIAt M' P kiF ∧ OutsideKI P M0 M' ∧
        RunsI env (.loop .empty cksOuter)
          ⟨{ st with mem := M }, cl6 P sh.toNat nb.toNat i x4 x5, []⟩
          (.br 0, ⟨{ st with mem := M' }, cl6 P sh.toNat nb.toNat nb.toNat y4 y5, []⟩) := by
  intro k
  induction k with
  | zero =>
    intro i ki M x4 x5 kiF s' hi hki hO H
    simp only [List.range'_zero, List.forIn_nil, pure, EStateM.pure] at H
    injection H with h1 h2
    subst h1 h2
    obtain rfl : i = nb.toNat := by omega
    exact ⟨M, x4, x5, rfl, hki, hO, RunsI.of_eq (RunsI.loop_out (np := 0) (nr := 0) (k := 0) rfl
      (outer_exit env st M P sh.toNat nb.toNat nb.toNat x4 x5 (Nat.le_refl _) nb.toNat_lt
        nb.toNat_lt)) rfl⟩
  | succ k ih =>
    intro i ki M x4 x5 kiF s' hi hki hO H
    have hs : M.size = 2162688 := by rw [hO.1, hs0]
    have htab := hO.tables htab0 hP
    have hpos := hO.pos hpos0
    have hi256 : i < 256 := by have := nb.toNat_lt; omega
    rw [List.range'_succ, List.forIn_cons] at H
    have hidx : (sh + UInt8.ofNat i).toUInt32.toNat = (sh.toNat + i) % 256 := by
      show (sh + UInt8.ofNat i).toNat = _
      rw [UInt8.toNat_add, UInt8.toNat_ofNat']; omega
    by_cases h16 : (sh.toNat + i) % 256 < 16
    · have h16' : (sh + UInt8.ofNat i).toUInt32.toNat < 16 := by rw [hidx]; exact h16
      simp only [ksBlockBody, bind, EStateM.bind, Vector.getE, getElem?_pos, h16', pure,
        EStateM.pure, spaceLoop_run] at H
      simp only [hidx] at H
      generalize hW : Lean.Loop.forIn Lean.Loop.mk _ (ksBitBody _) _ = W at H
      cases W with
      | error e s => simp at H
      | ok r g1 =>
      simp only at H
      obtain ⟨M1, hg1, hki1, hO1, hbits⟩ := bits_loop env st g P sh.toNat nb.toNat i
        ((1 : UInt8) <<< UInt8.ofNat i) M0 hs0 hP hPs
        ((5 - (ksSpace game (grlex2bits[(sh.toNat + i) % 256]'h16)).toInt).toNat + 1) ki _ M r g1
        (by omega) hki hO hW
      subst hg1
      obtain ⟨M2, y4, y5, hs2, hki2, hO2, hrun⟩ := ih (i + 1) r.1 M1 r.2.toBitVec
        ((1 : UInt8) <<< UInt8.ofNat i).toNat kiF s' (by omega) hki1 hO1 H
      have hkb : M.get! ((sh.toNat + i) % 256 + 1344) = grlex2bits[(sh.toNat + i) % 256]'h16 := by
        have := htab.grlex2bits _ h16
        simp only [u8, readLE_one, grlex2bitsAddr] at this
        rw [show (sh.toNat + i) % 256 + 1344 = 1344 + (sh.toNat + i) % 256 by omega]
        exact UInt8.toNat_inj.1 this
      have hks := kingSpace_sim env hmod { st with mem := M } game P
        (grlex2bits[(sh.toNat + i) % 256]'h16) hs hP (by rw [memBytes_eq]; omega) hpos
      exact ⟨M2, y4, y5, hs2, hki2, hO2, RunsI.loop_again (np := 0) (nr := 0) rfl
        (outer_iter env hmod st M M1 P sh.toNat nb.toNat i _ game r.2 x4 x5 hs (by omega)
          nb.toNat_lt (by omega) (by omega) hkb hks hbits) hrun⟩
    · -- the configuration index is past `grlex2bits`: the Lean run fails
      have h16' : ¬ (sh + UInt8.ofNat i).toUInt32.toNat < 16 := by rw [hidx]; exact h16
      simp only [ksBlockBody, bind, EStateM.bind, Vector.getE] at H
      rw [getElem?_neg grlex2bits (sh + UInt8.ofNat i).toUInt32.toNat h16'] at H
      simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at H

theorem kingSpaces_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fKingSpaces - env.module.imports.length]? =
      some Code.computeKingSpaces.toFunc := by
  rw [hmod]; rfl

theorem kingSpaces_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.computeKingSpaces.toFunc.typeIdx]? = some ⟨[.i32, .i32, .i32], []⟩ := by
  rw [hmod]; rfl

theorem kingSpaces_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fKingSpaces = some ⟨[.i32, .i32, .i32], []⟩ := by
  rw [hmod]; rfl

/-- The memory after zeroing `possibleKings`. -/
def zeroKI (M : ByteArray) (P : Nat) : ByteArray :=
  writeLE (writeLE M (P + 36) 4 0) (P + 40) 2 0

theorem zeroKI_at (M : ByteArray) (P : Nat) (hsz : P + 42 ≤ M.size) :
    KIAt (zeroKI M P) P { possibleKings := mkVector 6 0 } := by
  intro c hc
  have hv : (({ possibleKings := mkVector 6 0 } : KingInfo).possibleKings[c]'hc) = 0 := by
    have : ∀ c, c < 6 → (([0, 0, 0, 0, 0, 0] : List UInt8)[c]?) = some 0 := by decide
    have h := this c hc
    simp only [mkVector, List.replicate, Vector.getElem_mk] at h ⊢
    rw [List.getElem?_eq_getElem (l := ([0, 0, 0, 0, 0, 0] : List UInt8)) (i := c) hc] at h
    exact Option.some.inj h
  rw [hv]
  simp only [zeroKI]
  rcases (show c < 4 ∨ 4 ≤ c by omega) with h | h
  · rw [writeLE_get!_outside (by omega), writeLE_get!_inside h (by omega)]
    simp
  · rw [show P + 36 + c = P + 40 + (c - 4) by omega, writeLE_get!_inside (by omega) (by simp; omega)]
    simp

theorem zeroKI_out (M : ByteArray) (P : Nat) : OutsideKI P M (zeroKI M P) :=
  ⟨by simp [zeroKI], fun a ha => by
    simp only [zeroKI]; rw [writeLE_get!_outside (by omega), writeLE_get!_outside (by omega)]⟩

/-- **`computeKingSpaces` refines `Solver.computeKingSpaces`**, in inversion style: given the
Lean run, the wasm call leaves its `possibleKings` at `P + 36` and changes nothing else. -/
theorem kingSpaces_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (game : PosType) (P : Nat) (sh nb : UInt8)
    (hshnb : sh.toNat + nb.toNat ≤ 16) (hnb8 : nb.toNat ≤ 8) (hs : st.mem.size = memBytes)
    (htab : TablesAt st.mem) (hpos : PosAt st.mem P game) (hP : arenaAddr ≤ P)
    (hPs : P + 48 ≤ memBytes) {ki : KingInfo} {s' : Globals}
    (H : Solver.computeKingSpaces sh nb game g = .ok ki s') :
    ∃ mem', s' = g ∧
      Calls env fKingSpaces [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 sh.toNat),
        .i32 (BitVec.ofNat 32 nb.toNat)] st ([], { st with mem := mem' }) ∧
      KIAt mem' P ki ∧ OutsideKI P st.mem mem' := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 48 ≤ 2162688 := hPs
  have hs' : st.mem.size = 2162688 := hs
  rw [ks_eq_explicit] at H
  simp only [ksExplicit] at H
  generalize hW : forIn (List.range nb.toNat) _ (ksBlockBody sh game) g = W at H
  cases W with
  | error e s => simp at H
  | ok kiF g1 =>
  injection H with h1 h2
  subst h1 h2
  rw [List.range_eq_range'] at hW
  have hO1 := zeroKI_out st.mem P
  have hs1 : (zeroKI st.mem P).size = 2162688 := by rw [hO1.1, hs']
  obtain ⟨M', y4, y5, hg, hki, hO, hloop⟩ := outer_loop env hmod st g game P sh nb st.mem hshnb hnb8 hs' htab hpos
    hP' hPs' nb.toNat 0 _ (zeroKI st.mem P) (BitVec.ofNat 32 0) 0 kiF g1 (by omega)
    (zeroKI_at st.mem P (by omega)) hO1 hW
  have hl : Code.computeKingSpaces.toFunc.locals.map ValType.default =
      [.i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0)] := rfl
  have hbody : Runs env Code.computeKingSpaces.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 sh.toNat),
        .i32 (BitVec.ofNat 32 nb.toNat)] ++ Code.computeKingSpaces.toFunc.locals.map ValType.default, []⟩
      (.normal, ⟨{ st with mem := M' }, cl6 P sh.toNat nb.toNat nb.toNat y4 y5, []⟩) := by
    rw [hl]
    simp only [FnDef.toFunc, Code.computeKingSpaces, asm, List.cons_append, List.nil_append]
    iterate 8 hstep
    refine CleanupPileSim.block_loop (s1 := { st with mem := M' }) ?_ (Runs.nil _)
    simpa [zeroKI, cl6] using hloop
  exact ⟨M', hg, Calls.func (by rw [hmod]; decide) (kingSpaces_func hmod) (kingSpaces_type hmod)
    hbody, hki, hO⟩

end Seahaven.Webassembly.KingSpaceSim