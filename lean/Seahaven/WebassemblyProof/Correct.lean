import Seahaven.HandWasmCorrectness
import Seahaven.SolverIsCorrect
import Seahaven.WebassemblyProof.InitProof
import Seahaven.WebassemblyProof.Initial

/-!
# The hand-written binary is correct: `HandWasmCorrectness.WasmCorrectness`

The invariants over the wasm store are the Lean invariants `Inv0` / `Inv1` of
`solver_is_correct`, carried by the memory: some Lean `Globals` satisfying them is held in
memory (`GlobalsAt`), and the constant tables are in place.  The glue's write into the input
buffer (below the tables) touches neither.
-/

namespace Seahaven.WebassemblyProof.Correct

open Wasm Solver SolverSpec Seahaven.Webassembly Layout Code Rules HandWasmCorrectness

/-! ## The glue -/

theorem tables_congr_hi {M M' : ByteArray} (h : TablesAt M)
    (hc : ∀ a, 1024 ≤ a → a < hashmapAddr → M'.get! a = M.get! a) : TablesAt M' where
  bits2grlex i hi := by
    rw [u8_congr (hc _ (by simp only [bits2grlexAddr]; omega) (by simp [bits2grlexAddr, hashmapAddr]; omega))]; exact h.bits2grlex i hi
  grlex2bits i hi := by
    rw [u8_congr (hc _ (by simp only [grlex2bitsAddr]; omega) (by simp [grlex2bitsAddr, hashmapAddr]; omega))]; exact h.grlex2bits i hi
  closureInfos i hi := by
    rw [u8_congr (hc _ (by simp only [closureInfosAddr]; omega) (by simp [closureInfosAddr, hashmapAddr]; omega)),
      u8_congr (hc _ (by simp only [closureInfosAddr]; omega) (by simp [closureInfosAddr, hashmapAddr]; omega)),
      u8_congr (hc _ (by simp only [closureInfosAddr]; omega) (by simp [closureInfosAddr, hashmapAddr]; omega))]
    exact h.closureInfos i hi
  subsetTable i hi := by
    rw [show u16 M' (subsetTableAddr + 2 * i) = u16 M (subsetTableAddr + 2 * i) from
      readLE_congr (fun j hj => hc _ (by simp only [subsetTableAddr]; omega) (by simp [subsetTableAddr, hashmapAddr]; omega))]
    exact h.subsetTable i hi
  pileHashes i hi := by
    rw [show u32 M' (pileHashesAddr + 4 * i) = u32 M (pileHashesAddr + 4 * i) from
      readLE_congr (fun j hj => hc _ (by simp only [pileHashesAddr]; omega) (by simp [pileHashesAddr, hashmapAddr]; omega))]
    exact h.pileHashes i hi
  kingOnPileMap i hi := by
    rw [show u16 M' (kingOnPileMapAddr + 2 * i) = u16 M (kingOnPileMapAddr + 2 * i) from
      readLE_congr (fun j hj => hc _ (by simp only [kingOnPileMapAddr]; omega) (by simp [kingOnPileMapAddr, hashmapAddr]; omega))]
    exact h.kingOnPileMap i hi
  componentTable i hi := by
    rw [u8_congr (hc _ (by simp only [componentTableAddr]; omega) (by simp [componentTableAddr, hashmapAddr]; omega))]
    exact h.componentTable i hi


theorem wi_size (data : List UInt8) (st : Store Unit) (h : data.length ≤ st.mem.size) :
    (Glue.writeInput data st).mem.size = st.mem.size :=
  Initial.copySlice_size _ _ _ _ (by simp [ByteArray.size]) (by omega)

theorem wi_get (data : List UInt8) (st : Store Unit) (h : data.length ≤ st.mem.size) (a : Nat) :
    (Glue.writeInput data st).mem.get! a = if a < data.length then data.getD a 0 else st.mem.get! a := by
  show ((ByteArray.mk data.toArray).copySlice 0 st.mem 0 data.length).get! a = _
  rw [Initial.copySlice_get! _ _ _ _ _ (by simp [ByteArray.size]) (by omega)]
  by_cases ha : a < data.length
  · simp [ha, ByteArray.get!_eq_getD]
  · simp [ha]

theorem message_of_calls {func : String} {data : List UInt8} {st : Store Unit} {fi : Nat}
    {r : List Val} {st' : Store Unit} (hlen : data.length ≤ 64)
    (hfi : solverModule.exportedFunc? func = some fi)
    (hc : Calls (Glue.env solverModule) fi [.i32 (BitVec.ofNat 32 data.length)]
      (Glue.writeInput data st) (r, st')) :
    ∃ fuel, Glue.message solverModule fuel func data st = .ok (some r, st') := by
  obtain ⟨f, hf⟩ := hc
  refine ⟨f, ?_⟩
  simp only [Glue.message, show ¬ data.length > 64 by omega, if_false, hfi, Res.ofOption_some,
    Res.ok_bind]
  rw [hf]
  rfl

/-! ## The invariants -/

def Inv0H (st : Store Unit) : Prop := ∃ g, Inv0 g ∧ GlobalsAt st.mem g ∧ TablesAt st.mem

def Inv1H (sh : Shuffle) (st : Store Unit) : Prop := ∃ g, Inv1 sh g ∧ GlobalsAt st.mem g ∧ TablesAt st.mem

/-- The glue's write into the input buffer keeps the solver's state. -/
theorem wi_keep {data : List UInt8} {st : Store Unit} {g : Globals} (hlen : data.length ≤ 64)
    (hg : GlobalsAt st.mem g) (ht : TablesAt st.mem) :
    GlobalsAt (Glue.writeInput data st).mem g ∧ TablesAt (Glue.writeInput data st).mem := by
  have hs : st.mem.size = 2162688 := by have := hg.size; rwa [KingSpaceSim.memBytes_eq] at this
  have hlow : ∀ a, 64 ≤ a → (Glue.writeInput data st).mem.get! a = st.mem.get! a := fun a ha => by
    rw [wi_get _ _ (by omega), if_neg (by omega)]
  refine ⟨⟨hg.toLayoutAt.congr (wi_size _ _ (by omega)) fun a h1 _ => hlow a (by simp [card2pileAddr] at h1; omega),
    RecLoopProof.hashAt_congr hg.hashmap fun a h1 _ => hlow a (by omega)⟩,
    tables_congr_hi ht fun a h1 _ => hlow a (by omega)⟩

theorem wi_in {data : List UInt8} {st : Store Unit} (hsz : data.length ≤ st.mem.size) {j : Nat}
    (hj : j < data.length) : (Glue.writeInput data st).mem.get! j = data[j] := by
  rw [wi_get _ _ hsz, if_pos hj]; simp [List.getD_eq_getElem?_getD, hj]

/-! ## The theorem -/

theorem hand_wasm_correct : WasmCorrectness := by
  refine ⟨solverModule, Binary.decode_solver, Inv0H, Inv1H, ?_, fun sh st => ⟨?_, ?_, ?_⟩⟩
  · -- instantiation
    intro st h
    rw [Initial.instantiate_solver] at h
    injection h with h
    subst h
    exact ⟨emptyGlobals, inv0_emptyGlobals, Initial.globalsAt_init, Initial.tablesAt_init⟩
  · rintro ⟨g, h1, hg, ht⟩
    exact ⟨g, h1.toInv0, hg, ht⟩
  · -- initcard
    rintro ⟨g, h0, hg, ht⟩
    have hs : st.mem.size = 2162688 := by have := hg.size; rwa [KingSpaceSim.memBytes_eq] at this
    have hlen : sh.vector.toList.length = 52 := by simp
    obtain ⟨hg1, ht1⟩ := wi_keep (data := sh.vector.toList) (by omega) hg ht
    have hin : ∀ j (hj : j < 52), (Glue.writeInput sh.vector.toList st).mem.get! j = sh.vector[j] := by
      intro j hj
      rw [wi_in (by omega) (by omega)]
      simp
    obtain ⟨g', mem', hrun, hcall, hg', hfr⟩ := InitProof.initcard_sim (Glue.env solverModule) rfl _ g
      sh.vector (shuffle_isDeal sh) hg1.toLayoutAt hin
    obtain ⟨g'', hrun'', hinv⟩ := inv1_of_initcard sh h0
    have hgg : g' = g'' := by
      have := hrun.symm.trans hrun''
      simp only [EStateM.Result.ok.injEq, true_and] at this
      exact this
    subst hgg
    obtain ⟨fuel, hm⟩ := message_of_calls (func := "initcard") (fi := fInitcard) (data := sh.vector.toList) (by omega) rfl
      (by rw [hlen]; exact hcall)
    exact ⟨fuel, _, hm, g', hinv, hg', tables_congr_hi ht1 fun a _ h2 =>
      hfr a (Or.inl (by simp [hashmapAddr] at h2; omega))⟩
  · -- solve
    rintro ⟨g, h1, hg, ht⟩ s hreach
    have hs : st.mem.size = 2162688 := by have := hg.size; rwa [KingSpaceSim.memBytes_eq] at this
    have hpk := reachableValidDepths sh s hreach
    have hs10 := pilesKings_get10_lt16 s
    have hlen : (pilesKingsFromState s).toList.length = 11 := by simp
    obtain ⟨r, g'', hrun⟩ := solve_runs h1.1 h1.2.1 hpk hs10
    have hiff := reachableAnswer sh g h1 s hreach r g'' hrun
    obtain ⟨hcode, hcor', hm, hg''⟩ := solve_frame h1.1 h1.2.1 hpk hs10 hrun
    obtain ⟨hg1, ht1⟩ := wi_keep (data := (pilesKingsFromState s).toList) (by omega) hg ht
    have hin : ∀ j (hj : j < 11), (Glue.writeInput (pilesKingsFromState s).toList st).mem.get! j =
        (pilesKingsFromState s)[j] := by
      intro j hj
      rw [wi_in (by omega) (by omega)]
      simp
    obtain ⟨mem', hcall, hhash', hsz', hfr'⟩ := SolveProof.solve_sim (Glue.env solverModule) rfl _ g g''
      (pilesKingsFromState s) r hrun h1.1 hpk hg1.toLayoutAt ht1 hg1.hashmap hin
    obtain ⟨fuel, hmsg⟩ := message_of_calls (func := "solve") (fi := fSolve) (data := (pilesKingsFromState s).toList) (by omega) rfl
      (by rw [hlen]; exact hcall)
    have hBIG : 1472 + 2 * BIG_HASH_SIZE = 2098624 := rfl
    have hlay' : LayoutAt mem' g'' := by
      rw [hg'']
      have h := hg1.toLayoutAt.congr hsz' fun a h1 h2 => by
        simp only [card2pileAddr, arenaAddr] at h1 h2
        exact hfr' a (by omega) (by simp only [arenaAddr, arenaEnd, slotSize, arenaSlots]; omega)
      exact ⟨h.size, h.pos2card, h.card2pile, h.card2depth⟩
    have ht' : TablesAt mem' := tables_congr_hi ht1 fun a _ h2 => by
      simp only [hashmapAddr] at h2
      exact hfr' a (by omega) (by simp only [arenaAddr, arenaEnd, slotSize, arenaSlots]; omega)
    have hinv' : Inv1 sh g'' := by rw [hg''] at hcor' ⊢; exact h1.set_hashmap hm hcor'
    refine ⟨fuel, _, r.toNat, hmsg, ⟨g'', hinv', ⟨hlay', hhash'⟩, ht'⟩, ?_⟩
    rcases hcode with h | h
    · exact Or.inr ⟨by rw [h]; rfl, hiff.1 h⟩
    · refine Or.inl ⟨by rw [h]; rfl, fun hsol => ?_⟩
      exact absurd (h.symm.trans (hiff.2 hsol)) (by decide)

end Seahaven.WebassemblyProof.Correct
