import Seahaven.WebassemblyProof.ConvertProof

/-!
# `solve` refines `Solver.solve`

The export: length check, `convert` into the first arena slot, the solved test, then
`recCheck` and the two table lookups.  The Lean-side helpers (`resTail`, `resTail_inv`,
`sel_bridge`, `depthSum_le`) are taken over from the proof of the emscripten build.
-/

namespace Seahaven.WebassemblyProof.SolveProof

open Wasm Solver SolverSpec Seahaven.Webassembly Layout Code Asm CleanupPileSim MoveAcesSim
  DrainSim SlotProof RecProof RecLoopProof ConvertProof

/-- `Solver.solve` after the conversion, in the `hash ≠ 0` case. -/
def resTail (pk : Vector UInt8 11) (forcedKings : UInt16) (game : PosType) :
    EStateM Error Globals UInt8 := do
  let kingbit ← bits2grlex.getE ((← pk.getE 10) ^^^ 0xf).toUInt32
  let ci ← closureInfos.getE game.freePiles.toUInt32
  let solvable := (← recCheckSolvable game) &&&
                  (forcedKings >>> ci.shiftValue.toUInt16)
  let tableEntry ← subsetTable.getE (ci.offset.toUInt32 + solvable.toUInt32)
  if tableEntry &&& ((1 : UInt16) <<< kingbit.toUInt16) != 0 then
    return 0
  else
    return 2

/-- `solve`, with the conversion run named and the tail cut off as `resTail`. -/
theorem solve_eq (pk : Vector UInt8 11) :
    solve pk = (do
      let globals ← get
      match EStateM.run (convertFromPilesKings pk) (globals, emptyPosType) with
      | .error e _ => throw e
      | .ok forcedKings (globals', game) =>
        set globals'
        if game.hash == 0 then return 0
        resTail pk forcedKings game) := rfl

/-- What a successful `resTail` run consists of. -/
theorem resTail_inv (pk : Vector UInt8 11) (fk : UInt16) (game : PosType) (g : Globals)
    (r : UInt8) (g' : Globals) (H : (resTail pk fk game).run g = .ok r g') :
    ∃ (v : UInt16) (hk : (pk[10] ^^^ 15).toNat < 16) (hfp : game.freePiles.toNat < 11)
      (hidx : (closureInfos[game.freePiles.toNat]).offset.toNat +
          (v &&& (fk >>> (closureInfos[game.freePiles.toNat]).shiftValue.toUInt16)).toNat < 100),
      (recCheckSolvable game).run g = .ok v g' ∧
      r = if (subsetTable[(closureInfos[game.freePiles.toNat]).offset.toNat +
          (v &&& (fk >>> (closureInfos[game.freePiles.toNat]).shiftValue.toUInt16)).toNat] &&&
          ((1 : UInt16) <<< (bits2grlex[(pk[10] ^^^ 15).toNat]).toUInt16)) != 0 then 0 else 2 := by
  simp only [resTail, Vector.getE, bind, EStateM.bind, pure, throw, throwThe,
    MonadExceptOf.throw, EStateM.run] at H
  have h10 : pk[(10 : UInt32).toNat]? = some pk[10] := by simp
  rw [h10] at H
  simp only [EStateM.pure] at H
  cases hkb : bits2grlex[pk[10].toNat ^^^ 15]? with
  | none => simp [hkb, EStateM.throw] at H
  | some kb =>
  cases hci : closureInfos[game.freePiles.toNat]? with
  | none => simp [hkb, hci, EStateM.throw, EStateM.pure] at H
  | some ci =>
  cases hrec : recCheckSolvable game g with
  | error e s => simp [hkb, hci, hrec, EStateM.pure] at H
  | ok v g1 =>
  cases hsi : subsetTable[(ci.offset.toNat + (v.toNat &&& fk.toNat >>> (ci.shiftValue.toNat % 16 % 32))) %
      4294967296]? with
  | none => simp [hkb, hci, hrec, hsi, EStateM.throw, EStateM.pure] at H
  | some te =>
  simp [hkb, hci, hrec, hsi, EStateM.pure] at H
  obtain ⟨hk', hkbe⟩ := getElem?_eq_some_iff.1 hkb
  obtain ⟨hfp, hcie⟩ := getElem?_eq_some_iff.1 hci
  have e1 : (ci.offset.toNat + (v.toNat &&& fk.toNat >>> (ci.shiftValue.toNat % 16 % 32))) % 4294967296 =
      ci.offset.toNat + (v &&& fk >>> ci.shiftValue.toUInt16).toNat := by
    rw [Nat.mod_eq_of_lt (a := ci.shiftValue.toNat % 16) (by omega)]
    simp only [UInt16.toNat_and, UInt16.toNat_shiftRight, UInt8.toNat_toUInt16]
    apply Nat.mod_eq_of_lt
    have := Nat.and_le_left (n := v.toNat) (m := fk.toNat >>> (ci.shiftValue.toNat % 16))
    have := ci.offset.toNat_lt; have := v.toNat_lt; omega
  rw [e1] at hsi
  obtain ⟨hidx, hte⟩ := getElem?_eq_some_iff.1 hsi
  have hk : (pk[10] ^^^ 15).toNat < 16 := by rw [UInt8.toNat_xor]; exact hk'
  subst hcie
  refine ⟨v, hk, hfp, hidx, ?_⟩
  have hkb2 : bits2grlex[(pk[10] ^^^ 15).toNat] = kb := by
    rw [← hkbe]; congr 1
  rw [hkb2, hte]
  by_cases h0 : te &&& 1 <<< kb.toUInt16 = 0
  · simp only [h0, if_true, EStateM.pure, EStateM.Result.ok.injEq] at H
    obtain ⟨rfl, rfl⟩ := H
    simp [EStateM.run, hrec, h0]
  · simp only [h0, if_false, EStateM.pure, EStateM.Result.ok.injEq] at H
    obtain ⟨rfl, rfl⟩ := H
    simp [EStateM.run, hrec, h0]

theorem and_two_pow_zero (x k : Nat) : x &&& 2 ^ k = 0 ↔ x / 2 ^ k % 2 = 0 := by
  have ht : x.testBit k = decide (x / 2 ^ k % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  constructor
  · intro h
    have := congrArg (Nat.testBit · k) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit, ht] at this
    simp at this; omega
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : k = j
    · subst hj; simp [ht, h]
    · simp [hj]

theorem sel_bridge (te : UInt16) (kb : UInt8) (hkb : kb.toNat < 16) :
    (BitVec.ofNat 32 (te.toNat / 2 ^ kb.toNat) &&& 1#32 = 0) ↔ (te &&& 1 <<< kb.toUInt16 = 0) := by
  have hte := te.toNat_lt
  rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
    ofNat_and_ofNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (by decide),
    show (0 : BitVec 32) = 0#32 from rfl, ofNat_eq_zero32 (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)),
    Nat.and_one_is_mod,
    ← UInt16.toNat_inj, UInt16.toNat_and, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16,
    Nat.mod_eq_of_lt hkb]
  simp only [UInt16.toNat_one, Nat.one_shiftLeft]
  rw [Nat.mod_eq_of_lt (a := 2 ^ kb.toNat) (by have := Nat.pow_lt_pow_right (a := 2) (by decide) hkb; simpa using this),
    show UInt16.toNat 0 = 0 from rfl, and_two_pow_zero]

theorem foldl_depth_le : ∀ (l : List UInt8) (a : Nat), (∀ x ∈ l, x.toNat ≤ 5) →
    l.foldl (fun acc d => acc + d.toNat) a ≤ a + 5 * l.length := by
  intro l
  induction l with
  | nil => intro a _; simp
  | cons x l ih =>
    intro a h
    simp only [List.foldl_cons, List.length_cons]
    have := ih (a + x.toNat) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x List.mem_cons_self
    omega

theorem depthSum_le {g : Globals} {p : PosType} (h : SolverInvMerged g p) : DepthSum p ≤ 50 := by
  unfold DepthSum
  have := foldl_depth_le p.pileDepth.toList 0 (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [Vector.length_toList] at hi
    have := (h.toSolverInvBase.pileBase ⟨i, hi⟩).pileDepth_bound
    simpa [Vector.get] using this)
  simpa using this


/-- The locals of `solve`: `len fk ci kb sol`. -/
def sl (len fk ci kb sol : Nat) : List Val :=
  [.i32 (BitVec.ofNat 32 len), .i32 (BitVec.ofNat 32 fk), .i32 (BitVec.ofNat 32 ci),
   .i32 (BitVec.ofNat 32 kb), .i32 (BitVec.ofNat 32 sol)]

theorem solve_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fSolve - env.module.imports.length]? = some Code.solve.toFunc := by
  rw [hmod]; rfl

theorem solve_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.solve.toFunc.typeIdx]? = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem cond_bridge (te : UInt16) (kb : UInt8) (hkb : kb.toNat < 16) :
    (BitVec.ofNat 32 te.toNat &&& 1#32 <<< kb.toNat = 0) ↔ (te &&& 1 <<< kb.toUInt16 = 0) := by
  have hte := te.toNat_lt
  have hp : 2 ^ kb.toNat < 65536 := by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hkb; simpa using this
  have h1 : (1#32 <<< kb.toNat : BitVec 32) = BitVec.ofNat 32 (2 ^ kb.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.mod_eq_of_lt (show 1 < 2 ^ 32 by decide), Nat.one_shiftLeft]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [h1, ofNat_and_ofNat (by omega) (by omega), show (0 : BitVec 32) = 0#32 from rfl,
    ofNat_eq_zero32 (Nat.lt_of_le_of_lt Nat.and_le_right (by omega)),
    ← UInt16.toNat_inj, UInt16.toNat_and, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16,
    Nat.mod_eq_of_lt hkb]
  simp only [UInt16.toNat_one, Nat.one_shiftLeft]
  rw [Nat.mod_eq_of_lt (a := 2 ^ kb.toNat) hp]
  rfl

theorem solve_locals : Code.solve.toFunc.locals.map ValType.default = [z, z, z, z] := rfl

/-- **`solve` refines `Solver.solve`** on an 11-byte query. -/
theorem solve_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g g'' : Globals) (pk : Vector UInt8 11) (r : UInt8) (H : (solve pk).run g = .ok r g'')
    (hwf : WellFormedLayout g) (hpk : ValidDepths pk) (hg : LayoutAt st.mem g) (htab : TablesAt st.mem)
    (hhash : HashAt st.mem g.hashmap) (hin : ∀ j (hj : j < 11), st.mem.get! j = pk[j]) :
    ∃ mem', Calls env fSolve [.i32 (BitVec.ofNat 32 11)] st
        ([.i32 (BitVec.ofNat 32 r.toNat)], { st with mem := mem' }) ∧
      HashAt mem' g''.hashmap ∧ mem'.size = st.mem.size ∧
      ∀ a, ¬ (1472 ≤ a ∧ a < 2098624) → ¬ (arenaAddr ≤ a ∧ a < arenaEnd) → mem'.get! a = st.mem.get! a := by
  have hs : st.mem.size = 2162688 := hg.size
  obtain ⟨fk, q, M1, hconv, hcan, hcallC, hpos1, hO1⟩ := convert_sim env hmod st g pk arenaAddr emptyPosType
    hwf hpk hg htab (le_refl _) (by rw [KingSpaceSim.memBytes_eq]; simp [arenaAddr]) hin
  have H' : (if q.hash == 0 then (pure 0 : EStateM Error Globals UInt8) else resTail pk fk q).run g =
      .ok r g'' := by
    rw [solve_eq] at H
    simp only [EStateM.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at H hconv
    rw [hconv] at H
    simpa only [set, EStateM.set, bind, EStateM.bind, EStateM.run] using H
  have hM1 : ∀ a, a < arenaAddr → M1.get! a = st.mem.get! a := fun a ha => hO1.2 a (Or.inl ha)
  have hs1 : M1.size = 2162688 := by rw [hO1.1, hs]
  have hh1 : readLE M1 2098816 4 = q.hash.toNat := hpos1.hash
  have hH := q.hash.toNat_lt
  suffices hR : ∃ (mem' : ByteArray) (vs : List Val) (sig : Signal), Runs env Code.solve.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 11)] ++ Code.solve.toFunc.locals.map ValType.default, []⟩
      (sig, ⟨{ st with mem := mem' }, vs, [.i32 (BitVec.ofNat 32 r.toNat)]⟩) ∧
      HashAt mem' g''.hashmap ∧ mem'.size = st.mem.size ∧
      ∀ a, ¬ (1472 ≤ a ∧ a < 2098624) → ¬ (arenaAddr ≤ a ∧ a < arenaEnd) → mem'.get! a = st.mem.get! a by
    obtain ⟨mem', vs, sig, hR, h1, h2, h3⟩ := hR
    exact ⟨mem', Calls.func (by rw [hmod]; decide) (solve_func hmod) (solve_type hmod) hR, h1, h2, h3⟩
  rw [solve_locals]
  -- the common prefix: length test, conversion, solved test
  have pre : ∀ rr, Runs env (Instr.if_ .empty [.i32_const (UInt32.ofNat 0), .return_] [] :: (Code.solve.body.drop 11))
      ⟨{ st with mem := M1 }, [.i32 11#32, .i32 (BitVec.ofNat 32 fk.toNat), z, z, z],
        [.i32 (if (BitVec.ofNat 32 q.hash.toNat == 0) = true then 1 else 0)]⟩ rr →
      Runs env Code.solve.toFunc.body ⟨st, [.i32 (BitVec.ofNat 32 11)] ++ [z, z, z, z], []⟩ rr := by
    intro rr h
    simp only [Code.solve, FnDef.toFunc, z, asm, List.drop] at h ⊢
    iterate 3 hstep
    simp only [show decide ((11 : Nat) ≠ 11) = false from rfl, Bool.false_eq_true, if_false]
    refine MoveSim.skip_if ?_
    hstep
    refine Runs.cons (RunsI.call (convert_ftype hmod) hcallC) ?_
    simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.length_cons, List.length_nil]
    iterate 4 hstep [hh1]
    exact h
  by_cases hz : q.hash = 0
  · have hz' : q.hash.toNat = 0 := by rw [hz]; rfl
    rw [if_pos (by rw [hz]; rfl)] at H'
    simp only [pure, EStateM.pure, EStateM.run, EStateM.Result.ok.injEq] at H'
    obtain ⟨rfl, rfl⟩ := H'
    refine ⟨M1, [.i32 11#32, .i32 (BitVec.ofNat 32 fk.toNat), z, z, z], .ret, ?run, ?_, by rw [hs1, hs],
      fun a h1 h2 => ?_⟩
    case run =>
      refine pre _ ?_
      have he : (BitVec.ofNat 32 q.hash.toNat == 0) = true := by rw [hz']; rfl
      simp only [he, if_true, show UInt8.toNat 0 = 0 from rfl]
      refine MoveSim.ret_then (v := 1#32) (by decide) ?_
      hstep
      exact Runs.cons_abrupt (RunsI.return_ _) (by simp)
    · exact hashAt_congr hhash fun a _ ha => hM1 a (by simp [arenaAddr]; omega)
    · exact hO1.2 a (by simp [arenaAddr, arenaEnd, slotSize, arenaSlots] at h2 ⊢; omega)
  · rw [if_neg (by simp [hz])] at H'
    obtain ⟨v, hk, hfp, hidx, hrec, hr⟩ := resTail_inv pk fk q g r g'' H'
    have hlay1 : LayoutAt M1 g := hg.congr hO1.1 fun a _ ha => hM1 a ha
    have htab1 : TablesAt M1 := Outside.tables' hO1 htab (le_refl _)
    have hhash1 : HashAt M1 g.hashmap := hashAt_congr hhash fun a _ ha => hM1 a (by simp [arenaAddr]; omega)
    have hds := depthSum_le hcan.toSolverInvMerged
    obtain ⟨M2, hcallR, hhash2, hrw2⟩ := recContract env hmod (DepthSum q + 1) g q v g'' { st with mem := M1 }
      arenaAddr (by omega) hwf hcan hrec (le_refl _)
      (by simp [arenaAddr, arenaEnd, slotSize, arenaSlots]; omega) hlay1 htab1 hhash1 hpos1
    have hpk10 : M1.get! 10 = pk[10] := by rw [hM1 10 (by simp [arenaAddr])]; exact hin 10 (by omega)
    have hz' : (BitVec.ofNat 32 q.hash.toNat == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hH] at this
      exact hz (UInt32.toNat_inj.1 (by rw [this]; rfl))
    refine ⟨M2, [.i32 11#32, .i32 (BitVec.ofNat 32 fk.toNat), .i32 (BitVec.ofNat 32 (q.freePiles.toNat * 3)),
      .i32 (BitVec.ofNat 32 bits2grlex[(pk[10] ^^^ 15).toNat].toNat),
      .i32 (BitVec.ofNat 32 (v.toNat &&& fk.toNat / 2 ^ closureInfos[q.freePiles.toNat].shiftValue.toNat))],
      .normal, ?run, hhash2, ?_, fun a h1 h2 => ?_⟩
    case run =>
      refine pre _ ?_
      simp only [hz', Bool.false_eq_true, if_false]
      refine MoveSim.skip_if ?_
      simp only [Code.solve, asm, List.drop, z]
      have h10 := pk[10].toNat_lt
      have hx : BitVec.ofNat 32 pk[10].toNat ^^^ 15#32 = BitVec.ofNat 32 (pk[10] ^^^ 15).toNat := by
        have hb : pk[10].toNat ^^^ 15 < 256 := Nat.xor_lt_two_pow (n := 8) h10 (by decide)
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_xor, UInt8.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show pk[10].toNat < 2 ^ 32 by omega)]
        show pk[10].toNat ^^^ 15 = (pk[10].toNat ^^^ 15) % 2 ^ 32
        rw [Nat.mod_eq_of_lt (by omega)]
      have hkb : M1.get! ((pk[10] ^^^ 15).toNat + 1024) = bits2grlex[(pk[10] ^^^ 15).toNat] := by
        have := htab1.bits2grlex _ hk
        simp only [u8, readLE_one, bits2grlexAddr] at this
        rw [Nat.add_comm]; exact UInt8.toNat_inj.1 this
      iterate 4 hstep [hpk10]
      rw [hx]
      iterate 2 hstep [hkb]
      have hfpm : M1.get! (2098816 + 33) = q.freePiles := hpos1.get_freePiles
      have hfp' := freePiles_le hcan
      iterate 6 hstep [hfpm]
      refine Runs.cons (RunsI.call (recCheck_ftype hmod) hcallR) ?_
      simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.length_cons, List.length_nil]
      have hBIG : 1472 + 2 * BIG_HASH_SIZE = 2098624 := rfl
      have htab2 : TablesAt M2 := htab1.congr fun a ha => by
        simp [hashmapAddr] at ha
        exact hrw2.2 a (by rw [hBIG]; omega) (by simp [arenaAddr]; omega)
      have hci := htab2.closureInfos q.freePiles.toNat (by omega)
      have hsh2 : M2.get! (q.freePiles.toNat * 3 + 1040) = closureInfos[q.freePiles.toNat].shiftValue := by
        refine get!_of_u8 ?_
        rw [show q.freePiles.toNat * 3 + 1040 = closureInfosAddr + 3 * q.freePiles.toNat by simp [closureInfosAddr]; omega]
        exact hci.1
      have hoff2 : M2.get! (q.freePiles.toNat * 3 + 1042) = closureInfos[q.freePiles.toNat].offset := by
        refine get!_of_u8 ?_
        rw [show q.freePiles.toNat * 3 + 1042 = closureInfosAddr + 3 * q.freePiles.toNat + 2 by simp [closureInfosAddr]; omega]
        exact hci.2.2
      have hshl : closureInfos[q.freePiles.toNat].shiftValue.toNat < 16 := by
        have := shift_lt q; rwa [closureInfoOf_eq q hfp'] at this
      have hv := v.toNat_lt
      have hfk := fk.toNat_lt
      have hs2 : M2.size = 2162688 := by rw [hrw2.1, hs1]
      have hdiv : fk.toNat / 2 ^ closureInfos[q.freePiles.toNat].shiftValue.toNat < 65536 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hfk
      iterate 8 hstep [hsh2]
      have hS := and_shr_toNat v fk _ hshl
      rw [Nat.mod_eq_of_lt hshl] at hS
      rw [hS] at hidx
      have hsub := htab2.subsetTable _ hidx
      simp only [u16, subsetTableAddr] at hsub
      rw [show 1088 + 2 * (closureInfos[q.freePiles.toNat].offset.toNat +
          (v.toNat &&& fk.toNat / 2 ^ closureInfos[q.freePiles.toNat].shiftValue.toNat)) =
        (closureInfos[q.freePiles.toNat].offset.toNat +
          (v.toNat &&& fk.toNat / 2 ^ closureInfos[q.freePiles.toNat].shiftValue.toNat)) * 2 + 1088 by omega] at hsub
      have hS16 : v.toNat &&& fk.toNat / 2 ^ closureInfos[q.freePiles.toNat].shiftValue.toNat < 65536 :=
        Nat.lt_of_le_of_lt Nat.and_le_left hv
      have hkb16 : bits2grlex[(pk[10] ^^^ 15).toNat].toNat < 16 := by
        have hh : ∀ i : Fin 16, (bits2grlex.get i).toNat < 16 := by decide
        exact hh ⟨_, hk⟩
      have hoffl := closureInfos[q.freePiles.toNat].offset.toNat_lt
      iterate 9 hstep [hoff2, hsub]
      iterate 6 hstep
      hstep
      simp only [hS] at hr
      generalize subsetTable[closureInfos[q.freePiles.toNat].offset.toNat +
          (v.toNat &&& fk.toNat / 2 ^ closureInfos[q.freePiles.toNat].shiftValue.toNat)] = te at hr ⊢
      generalize bits2grlex[(pk[10] ^^^ 15).toNat] = kb at hr hkb16 ⊢
      subst hr
      by_cases hc : te &&& 1 <<< kb.toUInt16 = 0
      · rw [if_pos ((cond_bridge te kb hkb16).2 hc)]
        simp only [hc, bne_self_eq_false, Bool.false_eq_true, if_false]
        exact Runs.nil _
      · rw [if_neg (fun h => hc ((cond_bridge te kb hkb16).1 h))]
        have hb : (te &&& 1 <<< kb.toUInt16 != 0) = true := by simpa using hc
        simp only [hb, if_true]
        exact Runs.nil _
    · rw [hrw2.1, hs1, hs]
    · have hBIG : 1472 + 2 * BIG_HASH_SIZE = 2098624 := rfl
      simp only [arenaAddr, arenaEnd, slotSize, arenaSlots] at h2
      rw [hrw2.2 a (by rw [hBIG]; exact h1) (by simp [arenaAddr]; omega)]
      exact hO1.2 a (by simp [arenaAddr]; omega)

/-- A query of the wrong length is answered with 255 and changes nothing. -/
theorem solve_badlen {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ) (len : Nat)
    (hlen : len < 2 ^ 32) (h11 : len ≠ 11) :
    Calls env fSolve [.i32 (BitVec.ofNat 32 len)] st ([.i32 (BitVec.ofNat 32 255)], st) := by
  have hR : Runs env Code.solve.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 len)] ++ Code.solve.toFunc.locals.map ValType.default, []⟩
      (.ret, ⟨st, [.i32 (BitVec.ofNat 32 len), z, z, z, z], [.i32 (BitVec.ofNat 32 255)]⟩) := by
    rw [solve_locals]
    simp only [Code.solve, FnDef.toFunc, z, asm]
    iterate 3 hstep
    have hd : decide (len ≠ 11) = true := by simpa using h11
    simp only [hd, if_true]
    refine MoveSim.ret_then (v := 1#32) (by decide) ?_
    hstep
    exact Runs.cons_abrupt (RunsI.return_ _) (by simp)
  exact Calls.func (by rw [hmod]; decide) (solve_func hmod) (solve_type hmod) hR

end Seahaven.WebassemblyProof.SolveProof
