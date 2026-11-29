import Seahaven.Wasm.Func6Contract
import Seahaven.Wasm.Emscripten

/-!
# Func 8: the result branch

`if (game.hash) result = <recCheck + table lookups> else result = SUCCESS`, against the
part of `Solver.solve` after the conversion (`resTail`), with the call to func 6 taken
from its contract (`Func6Contract.Contract`).
-/

namespace Wasm.ResSim

open Wasm SolverLayout SolverCode8 Solver SolverSpec Func6Contract

set_option linter.unusedSimpArgs false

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
  simp only [resTail, Vector.getE, bind, EStateM.bind, pure, EStateM.pure, throw, throwThe,
    MonadExceptOf.throw, EStateM.throw, EStateM.run] at H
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

theorem funcType6 {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun : env.module.funcs[4]? = some SolverCode.func6)
    (hty : env.module.types[0]? = some ⟨[.i32], [.i32]⟩) :
    env.module.funcType? 6 = some ⟨[.i32], [.i32]⟩ := by
  have h6 : SolverCode.func6.typeIdx = 0 := rfl
  simp only [Module.funcType?, himp, show ¬ (6 < 2) by decide, dite_false, Nat.reduceSub, hfun,
    Option.map_some, h6, Option.bind_some, hty]

/-- **The `hash ≠ 0` branch.** -/
theorem resT_sim {σ} (env : Env σ) (hc : Contract env) (himp : env.module.imports.length = 2)
    (hfun : env.module.funcs[4]? = some SolverCode.func6)
    (hty : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (st : Store σ) (M : ByteArray) (g g'' : Globals) (game : PosType) (pk : Vector UInt8 11)
    (fk : UInt16) (r : UInt8) (n F e : Nat) (ls : List Val)
    (H : (resTail pk fk game).run g = .ok r g'')
    (hwf : WellFormedLayout g) (hcan : IsCanonicalPos g game)
    (hreal : ∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g.pos2card[q]'hq)[dd]'hd).toNat < 64)
    (hn : DepthSum game < n) (hF : 2099400 + 48 * n ≤ F) (hFtop : F + 48 ≤ stackTop)
    (hMs : stackTop ≤ M.size) (hsz : M.size < 2 ^ 32)
    (hlay : LayoutAt M g) (htab : TablesAt M) (hhash : HashAt M g.hashmap)
    (hpos : PosAt M (F + 12) game)
    (he : F ≤ e) (he2 : e + 11 ≤ M.size) (hpk : M.get! (e + 10) = pk[10])
    (hlen : ls.length = 26) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 e)))
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl16 : ls[16]? = some (.i32 (BitVec.ofNat 32 fk.toNat))) :
    ∃ M' : ByteArray,
      Runs env f8resT ⟨{ st with mem := M, globals := #[.i32 (BitVec.ofNat 32 F)] }, ls, []⟩
        (.normal, ⟨{ st with mem := M', globals := #[.i32 (BitVec.ofNat 32 F)] },
          (ls.set 0 (.i32 (BitVec.ofNat 32 pk[10].toNat))).set 1
            (.i32 (BitVec.ofNat 32 (game.freePiles.toNat * 3))),
          [.i32 (BitVec.ofNat 32 r.toNat)]⟩) ∧
      M'.size = M.size ∧ HashAt M' g''.hashmap ∧ ∀ a, ¬ F6Writable F n a → M'.get! a = M.get! a := by
  obtain ⟨v, hk, hfp, hidx, hrec, rfl⟩ := resTail_inv pk fk game g r g'' H
  have hl0' : 0 < ls.length := by omega
  obtain ⟨mem', hcall, hms', hhash', hframe⟩ := hc n g game v g''
    { st with mem := M, globals := #[.i32 (BitVec.ofNat 32 F)] } (F + 12) F hn hwf hcan hreal hrec rfl
    hF (by omega) (by omega) hMs hsz hlay htab hhash hpos
  refine ⟨mem', ?_, hms', hhash', hframe⟩
  simp only [f8resT]
  wstep [hl0, hl0']
  have he32 : e < 2 ^ 32 := by omega
  wstep [hpk]
  wstep [hl0']
  wstep
  wstep
  have hfk : fk.toNat < 65536 := fk.toNat_lt
  have hl16' : 16 < ls.length := by omega
  wstep [List.getElem?_set_ne, List.length_set, hl16, hl16']
  wstep
  wstep
  have hl2' : 2 < ls.length := by omega
  wstep [List.getElem?_set_ne, List.length_set, hl2, hl2']
  have hF32 : F < 2 ^ 32 := by have : stackTop = 2164848 := rfl; omega
  have hMs' : 2164848 ≤ M.size := hMs
  have hfpM : M.get! (F + 45) = game.freePiles := by
    have := hpos.freePiles; simp only [u8, readLE_one] at this
    exact UInt8.toNat_inj.1 (by rw [show F + 45 = F + 12 + 33 by omega]; exact this)
  wstep [hfpM]
  wstep
  wstep
  have hl1' : 1 < ls.length := by omega
  wstep [List.length_set, hl1']
  have hci := htab.closureInfos _ hfp
  simp only [u8, readLE_one, closureInfosAddr] at hci
  have hshM : M.get! (game.freePiles.toNat * 3 + 1040) = closureInfos[game.freePiles.toNat].shiftValue :=
    UInt8.toNat_inj.1 (by rw [show game.freePiles.toNat * 3 + 1040 = 1040 + 3 * game.freePiles.toNat by omega]; exact hci.1)
  have hfp3 : game.freePiles.toNat * 3 % 4294967296 = game.freePiles.toNat * 3 := Nat.mod_eq_of_lt (by omega)
  wstep [hshM]
  wstep
  wstep [List.getElem?_set_ne, List.length_set, hl2, hl2']
  wstep
  wstep
  refine Runs.cons (RunsI.call (funcType6 env himp hfun hty) hcall) ?_
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero]
  have hsh16 : closureInfos[game.freePiles.toNat].shiftValue.toNat < 16 := by
    have : ∀ i (h : i < 11), closureInfos[i].shiftValue.toNat < 16 := by decide
    exact this _ hfp
  have hsol : v.toNat &&& fk.toNat / 2 ^ (closureInfos[game.freePiles.toNat].shiftValue.toNat % 32) =
      (v &&& fk >>> closureInfos[game.freePiles.toNat].shiftValue.toUInt16).toNat := by
    simp only [UInt16.toNat_and, UInt16.toNat_shiftRight, UInt8.toNat_toUInt16, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : closureInfos[game.freePiles.toNat].shiftValue.toNat < 32),
      Nat.mod_eq_of_lt hsh16]
  have hv16 : v.toNat < 65536 := v.toNat_lt
  have hfkd : fk.toNat / 2 ^ (closureInfos[game.freePiles.toNat].shiftValue.toNat % 32) < 65536 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hfk
  have hfkd' : fk.toNat / 2 ^ closureInfos[game.freePiles.toNat].shiftValue.toNat < 65536 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hfk
  have hsol' : fk.toNat / 2 ^ closureInfos[game.freePiles.toNat].shiftValue.toNat &&& v.toNat =
      (v &&& fk >>> closureInfos[game.freePiles.toNat].shiftValue.toUInt16).toNat := by
    rw [Nat.and_comm, ← hsol, Nat.mod_eq_of_lt (by omega : closureInfos[game.freePiles.toNat].shiftValue.toNat < 32)]
  wstep [hsol']
  generalize hS : (v &&& fk >>> closureInfos[game.freePiles.toNat].shiftValue.toUInt16) = sol at hidx ⊢
  have hS16 : sol.toNat < 65536 := sol.toNat_lt
  wstep
  wstep [List.getElem?_set_self, List.length_set, hl1']
  have hlow : ∀ a, a < 1472 → mem'.get! a = M.get! a := fun a ha => hframe a (by
    simp only [F6Writable, hashmapAddr, hitAddr, missAddr, BIG_HASH_SIZE]; omega)
  have hMs2 : 2164848 ≤ mem'.size := by rw [hms']; exact hMs
  have hofM : mem'.get! (game.freePiles.toNat * 3 + 1042) = closureInfos[game.freePiles.toNat].offset := by
    rw [hlow _ (by omega)]
    exact UInt8.toNat_inj.1 (by rw [show game.freePiles.toNat * 3 + 1042 = 1040 + 3 * game.freePiles.toNat + 2 by omega]; exact hci.2.2)
  wstep [List.getElem?_set_self, List.length_set, hl1']
  wstep [hofM]
  have hof8 := closureInfos[game.freePiles.toNat].offset.toNat_lt
  wstep
  wstep
  have hteM : readLE mem' (sol.toNat * 2 + closureInfos[game.freePiles.toNat].offset.toNat * 2 + 1088) 2 =
      (subsetTable[closureInfos[game.freePiles.toNat].offset.toNat + sol.toNat]'hidx).toNat := by
    rw [← htab.subsetTable _ hidx]
    simp only [u16, subsetTableAddr]
    rw [show sol.toNat * 2 + closureInfos[game.freePiles.toNat].offset.toNat * 2 + 1088 =
      1088 + 2 * (closureInfos[game.freePiles.toNat].offset.toNat + sol.toNat) by omega]
    exact readLE_congr (fun j hj => hlow _ (by omega))
  have hmod : (sol.toNat * 2 + closureInfos[game.freePiles.toNat].offset.toNat * 2) % 4294967296 =
      sol.toNat * 2 + closureInfos[game.freePiles.toNat].offset.toNat * 2 := Nat.mod_eq_of_lt (by omega)
  wstep
  wstep [hteM]
  wstep [List.getElem?_set_ne, List.getElem?_set_self, List.length_set, hl0']
  wstep
  have hx : BitVec.ofNat 32 pk[10].toNat ^^^ 15#32 = BitVec.ofNat 32 (pk[10] ^^^ 15).toNat := by
    apply BitVec.eq_of_toNat_eq
    have := pk[10].toNat_lt
    simp only [BitVec.toNat_xor, toNat_ofNat32, UInt8.toNat_xor]
    rw [Nat.mod_eq_of_lt (by omega : pk[10].toNat < 2 ^ 32)]
    have h15 : pk[10].toNat ^^^ 15 < 16 := by rw [UInt8.toNat_xor] at hk; exact hk
    rw [show UInt8.toNat 15 = 15 from rfl, Nat.mod_eq_of_lt (show (15 : Nat) < 2 ^ 32 by decide),
      Nat.mod_eq_of_lt (show pk[10].toNat ^^^ 15 < 2 ^ 32 by omega)]
  wstep [hx]
  have hkbM : mem'.get! ((pk[10] ^^^ 15).toNat + 1024) = bits2grlex[(pk[10] ^^^ 15).toNat] := by
    rw [hlow _ (by omega)]
    have := htab.bits2grlex _ hk
    simp only [u8, readLE_one, bits2grlexAddr] at this
    exact UInt8.toNat_inj.1 (by rw [Nat.add_comm]; exact this)
  have hk32 : (pk[10] ^^^ 15).toNat % 4294967296 = (pk[10] ^^^ 15).toNat := Nat.mod_eq_of_lt (by omega)
  wstep [hkbM]
  have hkb16 : bits2grlex[(pk[10] ^^^ 15).toNat].toNat < 16 := by
    have : ∀ i (h : i < 16), bits2grlex[i].toNat < 16 := by decide
    exact this _ hk
  generalize bits2grlex[(pk[10] ^^^ 15).toNat] = kb at hkb16 ⊢
  generalize subsetTable[closureInfos[game.freePiles.toNat].offset.toNat + sol.toNat] = te
  have hte16 : te.toNat < 65536 := te.toNat_lt
  wstep
  wstep
  wstep
  wstep
  by_cases h0 : te &&& 1 <<< kb.toUInt16 = 0
  · rw [if_pos ((sel_bridge te kb hkb16).2 h0)]
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, if_false]
    exact Runs.nil _
  · rw [if_neg (fun h => h0 ((sel_bridge te kb hkb16).1 h))]
    simp only [h0, bne_iff_ne, ne_eq, not_false_eq_true, decide_true, if_true]
    exact Runs.nil _

/-- The host state after one more response. -/
def posted (h : Emscripten.HostState) (bytes : List UInt8) : Emscripten.HostState :=
  { h with responses := bytes :: h.responses }

/-- **The tail**: `result[11] = r`, `emscripten_worker_respond(result, 12)`, and the
stack pointer restored. -/
theorem tail_sim (env : Env Emscripten.HostState) (hhost : env.host = Emscripten.host env.module)
    (himp : env.module.imports.length = 2) (t : Nat)
    (hi1 : env.module.imports[1]? = some ⟨"a", "b", t⟩)
    (ht : env.module.types[t]? = some ⟨[.i32, .i32], []⟩)
    (st : Store Emscripten.HostState) (M : ByteArray) (F : Nat) (r : UInt8) (ls : List Val)
    (hF : F + 48 ≤ M.size) (hsz : M.size < 2 ^ 32)
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F))) :
    Runs env f8tail
      ⟨{ st with mem := M, globals := #[.i32 (BitVec.ofNat 32 F)] }, ls,
        [.i32 (BitVec.ofNat 32 r.toNat), .i32 (BitVec.ofNat 32 F)]⟩
      (.normal, ⟨{ st with mem := M.set! (F + 11) r, globals := #[.i32 (BitVec.ofNat 32 (F + 48))], host := posted st.host ((M.set! (F + 11) r).extract F (F + 12)).toList }, ls, []⟩) := by
  have hF32 : F < 2 ^ 32 := by omega
  have hr := r.toNat_lt
  simp only [f8tail]
  wstep
  rw [UInt8.ofNat_toNat]
  wstep [hl2]
  wstep
  have hft : env.module.funcType? 1 = some ⟨[.i32, .i32], []⟩ := by
    simp only [Module.funcType?, himp, show 1 < 2 by decide, dite_true]
    have h1 : env.module.imports[1] = ⟨"a", "b", t⟩ := by
      have := hi1; rw [List.getElem?_eq_some_iff] at this; obtain ⟨_, h⟩ := this; exact h
    simp only [h1, Option.bind_some, ht]
  have hcall : Calls env 1 [.i32 (BitVec.ofNat 32 F), .i32 12#32]
      { st with mem := M.set! (F + 11) r, globals := #[.i32 (BitVec.ofNat 32 F)] }
      ([], { st with mem := M.set! (F + 11) r, globals := #[.i32 (BitVec.ofNat 32 F)], host := posted st.host ((M.set! (F + 11) r).extract F (F + 12)).toList }) := by
    refine ⟨1, ?_⟩
    simp only [invoke, himp, show 1 < 2 by decide, if_true, hhost, Emscripten.host, hi1]
    have h12 : (12#32 : BitVec 32).toNat = 12 := rfl
    simp only [toNat_ofNat32, Nat.mod_eq_of_lt hF32, h12, ByteArray.size_set!]
    rw [if_neg (by omega)]
    rfl
  refine Runs.cons (RunsI.call hft hcall) ?_
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero]
  wstep [hl2]
  wstep
  wstep
  wstep
  simp only [Array.size, List.length_cons, List.length_nil, Nat.zero_add, Nat.zero_lt_one, if_true]
  exact Runs.nil _

/-- **From the drain's end to the function's end**: `if (hash) …`, then the tail. -/
theorem finish_sim (env : Env Emscripten.HostState) (hc : Contract env)
    (hhost : env.host = Emscripten.host env.module) (himp : env.module.imports.length = 2)
    (hfun : env.module.funcs[4]? = some SolverCode.func6)
    (hty : env.module.types[0]? = some ⟨[.i32], [.i32]⟩) (t : Nat)
    (hi1 : env.module.imports[1]? = some ⟨"a", "b", t⟩)
    (ht : env.module.types[t]? = some ⟨[.i32, .i32], []⟩)
    (st : Store Emscripten.HostState) (M : ByteArray) (g g'' : Globals) (game : PosType)
    (pk : Vector UInt8 11) (fk : UInt16) (r : UInt8) (n F e : Nat) (ls : List Val)
    (H : (if game.hash == 0 then (pure 0 : EStateM Error Globals UInt8) else resTail pk fk game).run g =
      .ok r g'')
    (hwf : WellFormedLayout g) (hcan : IsCanonicalPos g game)
    (hreal : ∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g.pos2card[q]'hq)[dd]'hd).toNat < 64)
    (hn : DepthSum game < n) (hF : 2099400 + 48 * n ≤ F) (hFtop : F + 48 ≤ stackTop)
    (hMs : stackTop ≤ M.size) (hsz : M.size < 2 ^ 32)
    (hlay : LayoutAt M g) (htab : TablesAt M) (hhash : HashAt M g.hashmap)
    (hpos : PosAt M (F + 12) game)
    (he : F ≤ e) (he2 : e + 11 ≤ M.size) (hpk : M.get! (e + 10) = pk[10])
    (hlen : ls.length = 26) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 e)))
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl6 : ls[6]? = some (.i32 game.hash.toBitVec))
    (hl16 : ls[16]? = some (.i32 (BitVec.ofNat 32 fk.toNat))) :
    ∃ (M2 : ByteArray) (ls' : List Val),
      Runs env (f8mid2 ++ [.if_ (.val .i32) f8resT f8resE] ++ f8tail)
        ⟨{ st with mem := M, globals := #[.i32 (BitVec.ofNat 32 F)] }, ls, []⟩
        (.normal, ⟨{ st with mem := M2.set! (F + 11) r, globals := #[.i32 (BitVec.ofNat 32 (F + 48))], host := posted st.host ((M2.set! (F + 11) r).extract F (F + 12)).toList }, ls', []⟩) ∧
      M2.size = M.size ∧ HashAt M2 g''.hashmap ∧ ∀ a, ¬ F6Writable F n a → M2.get! a = M.get! a := by
  have hl2' : 2 < ls.length := by omega
  have hl6' : 6 < ls.length := by omega
  have hMs' : 2164848 ≤ M.size := hMs
  have hstk : stackTop = 2164848 := rfl
  by_cases h0 : game.hash = 0
  · simp only [h0, beq_self_eq_true, if_true, EStateM.run, pure, EStateM.pure,
      EStateM.Result.ok.injEq] at H
    obtain ⟨rfl, rfl⟩ := H
    refine ⟨M, ls, ?_, rfl, hhash, fun _ _ => rfl⟩
    simp only [f8mid2, List.cons_append, List.nil_append]
    wstep [hl2, hl2']
    wstep [hl6, hl6']
    refine Runs.if_head_else (np := 0) (nr := 1) (s := [.i32 (BitVec.ofNat 32 F)]) (sig := .normal) (c1 := ⟨{ st with mem := M, globals := #[.i32 (BitVec.ofNat 32 F)] }, ls, [.i32 (BitVec.ofNat 32 (0 : UInt8).toNat)]⟩) rfl (by simp [h0]) ?_ ?_
    · simp only [f8resE]; wstep; exact Runs.nil _
    · simp only [afterBlock, List.drop_zero, List.take_succ_cons, List.take_zero, List.singleton_append]
      exact tail_sim env hhost himp t hi1 ht st M F 0 ls (by omega) hsz hl2
  · have H' : (resTail pk fk game).run g = .ok r g'' := by
      simpa [h0] using H
    obtain ⟨M', hrun, hMs2, hhash', hframe⟩ := resT_sim env hc himp hfun hty st M g g'' game pk fk r n F e ls
      H' hwf hcan hreal hn hF hFtop hMs hsz hlay htab hhash hpos he he2 hpk hlen hl0 hl2 hl16
    refine ⟨M', (ls.set 0 (.i32 (BitVec.ofNat 32 pk[10].toNat))).set 1 (.i32 (BitVec.ofNat 32 (game.freePiles.toNat * 3))), ?_, hMs2, hhash', hframe⟩
    simp only [f8mid2, List.cons_append, List.nil_append]
    wstep [hl2, hl2']
    wstep [hl6, hl6']
    refine Runs.if_head_then (np := 0) (nr := 1) (s := [.i32 (BitVec.ofNat 32 F)]) rfl rfl (fun h => h0 (UInt32.toBitVec_inj.1 h)) hrun ?_
    simp only [afterBlock, List.drop_zero, List.take_succ_cons, List.take_zero, List.singleton_append]
    refine tail_sim env hhost himp t hi1 ht st M' F r _ (by omega) (by omega) ?_
    simp [List.getElem?_set_ne, hl2]

end Wasm.ResSim
