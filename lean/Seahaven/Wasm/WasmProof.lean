import Seahaven.WasmCorrectness
import Seahaven.SolverIsCorrect
import Seahaven.Wasm.Func6Final
import Seahaven.Wasm.InitcardSim
import Seahaven.Wasm.Initial
import Seahaven.Wasm.Decoded

/-!
# The deployed binary is correct: `WasmCorrectness`

The invariants over the wasm store are the Lean invariants `Inv0` / `Inv1` of
`solver_is_correct`, carried by the memory: some Lean `Globals` satisfying them is held by
the solver's globals in memory (`GlobalsAt`), the constant tables are in place, and the stack
pointer and memory size are the initial ones (`Base`).  The allocator's changes before a call
(`Prepared`) touch none of this.
-/

namespace Wasm.WasmProof

open Wasm SolverLayout SolverCode Solver SolverSpec WasmCorrectness Emscripten Rules

/-- The stack pointer and the memory size, as after instantiation. -/
def Base (st : Store HostState) : Prop :=
  st.globals = #[.i32 (BitVec.ofNat 32 2164848)] ∧ st.mem.size = 290 * pageSize

def Inv0W (st : Store HostState) : Prop :=
  ∃ g, Inv0 g ∧ GlobalsAt st.mem g ∧ TablesAt st.mem ∧ Base st

def Inv1W (sh : Shuffle) (st : Store HostState) : Prop :=
  ∃ g, Inv1 sh g ∧ GlobalsAt st.mem g ∧ TablesAt st.mem ∧ Base st

/-! ## The allocator's changes keep the invariants -/

section Prepared

variable {data : List UInt8} {st st1 : Store HostState} {e : BitVec 32}

theorem readLE_prep (hP : Prepared data st st1 e) {a n : Nat}
    (h : ∀ k, k < n → ¬ AllocOwned (a + k)) : readLE st1.mem a n = readLE st.mem a n :=
  readLE_congr fun k hk => hP.2.2.2.2.2.2.2 _ (h k hk)

theorem prep_globalsAt (hP : Prepared data st st1 e) {g : Globals} (hg : GlobalsAt st.mem g) :
    GlobalsAt st1.mem g where
  size := by rw [hP.1]; exact hg.size
  pos2card p d hp hd := by
    rw [u8, readLE_prep hP (fun k hk => by simp only [AllocOwned, pos2cardAddr]; omega)]
    exact hg.pos2card p d hp hd
  card2pile c h := by
    rw [u8, readLE_prep hP (fun k hk => by simp only [AllocOwned, card2pileAddr]; omega)]
    exact hg.card2pile c h
  card2depth c h := by
    rw [u8, readLE_prep hP (fun k hk => by simp only [AllocOwned, card2depthAddr]; omega)]
    exact hg.card2depth c h
  hashmap i h := by
    rw [u16, readLE_prep hP (fun k hk => by
      simp only [AllocOwned, hashmapAddr, BIG_HASH_SIZE] at h ⊢; omega)]
    exact hg.hashmap i h

theorem prep_tablesAt (hP : Prepared data st st1 e) (ht : TablesAt st.mem) : TablesAt st1.mem where
  bits2grlex i h := by
    rw [u8, readLE_prep hP (fun k hk => by simp only [AllocOwned, bits2grlexAddr]; omega)]
    exact ht.bits2grlex i h
  grlex2bits i h := by
    rw [u8, readLE_prep hP (fun k hk => by simp only [AllocOwned, grlex2bitsAddr]; omega)]
    exact ht.grlex2bits i h
  closureInfos i h := by
    simp only [u8]
    rw [readLE_prep hP (fun k hk => by simp only [AllocOwned, closureInfosAddr]; omega),
      readLE_prep hP (fun k hk => by simp only [AllocOwned, closureInfosAddr]; omega),
      readLE_prep hP (fun k hk => by simp only [AllocOwned, closureInfosAddr]; omega)]
    exact ht.closureInfos i h
  subsetTable i h := by
    rw [u16, readLE_prep hP (fun k hk => by simp only [AllocOwned, subsetTableAddr]; omega)]
    exact ht.subsetTable i h
  pileHashes i h := by
    rw [u32, readLE_prep hP (fun k hk => by simp only [AllocOwned, pileHashesAddr]; omega)]
    exact ht.pileHashes i h
  kingOnPileMap i h := by
    rw [u16, readLE_prep hP (fun k hk => by simp only [AllocOwned, kingOnPileMapAddr]; omega)]
    exact ht.kingOnPileMap i h
  componentTable i h := by
    rw [u8, readLE_prep hP (fun k hk => by simp only [AllocOwned, componentTableAddr]; omega)]
    exact ht.componentTable i h

theorem prep_base (hP : Prepared data st st1 e) (hb : Base st) : Base st1 :=
  ⟨hP.2.2.1.trans hb.1, hP.1.trans hb.2⟩

end Prepared

/-! ## Exports and the empty constructor function -/

theorem callExport_eq (name : String) (fi : Nat) (h : solverModule.exportedFunc? name = some fi)
    (fuel : Nat) (args : List Val) (st : Store HostState) :
    callExport solverModule fuel name args st = invoke (env solverModule) fuel fi args st := by
  simp [callExport, h, Res.ofOption]

theorem ctors (st : Store HostState) : callExport solverModule 2 "d" [] st = .ok ([], st) := by
  rw [callExport_eq "d" 10 rfl]
  rfl

/-! ## Facts about the Lean globals -/

theorem hreal_of_wf {g : Globals} (hwf : WellFormedLayout g) :
    ∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g.pos2card[q]'hq)[dd]'hd).toNat < 64 := by
  intro q dd hq hd
  have h := hwf.pos2card_real ⟨q, hq⟩ ⟨dd, hd⟩
  have e : (g.pos2card.get ⟨q, hq⟩).get ⟨dd, hd⟩ = (g.pos2card[q]'hq)[dd]'hd := rfl
  rw [e] at h
  obtain ⟨h1, h2, -⟩ := h
  rw [SUIT_toNat] at h1
  rw [VALUE_toNat] at h2
  constructor <;> omega

theorem globalsAt_set_hashmap {M : ByteArray} {g : Globals} {hm : Vector UInt16 BIG_HASH_SIZE}
    (hlay : LayoutAt M g) (hh : Func6Contract.HashAt M hm) :
    GlobalsAt M { g with hashmap := hm } :=
  ⟨hlay.size, hlay.pos2card, hlay.card2pile, hlay.card2depth, hh⟩

/-! ## The theorem -/

theorem wasm_correct : WasmCorrectness := by
  refine ⟨solverModule, Decoded.decode_solver, Inv0W, Inv1W, ?_, fun sh st => ⟨?_, ?_, ?_⟩⟩
  · -- instantiation and the constructors
    intro st h
    rw [Initial.instantiate_solver] at h
    injection h with h
    subst h
    exact ⟨2, _, ctors _, emptyGlobals, inv0_emptyGlobals, Initial.globalsAt_init,
      Initial.tablesAt_init, rfl, Initial.initMem_size⟩
  · rintro ⟨g, h1, hg, ht, hb⟩
    exact ⟨g, h1.toInv0, hg, ht, hb⟩
  · -- initcard
    rintro ⟨g, h0, hg, ht, hb⟩ st1 e hP
    have hg1 := prep_globalsAt hP hg
    have ht1 := prep_tablesAt hP ht
    have hb1 := prep_base hP hb
    have hlen : sh.vector.toList.length = 52 := by simp
    obtain ⟨g', m', hrun, ⟨fuel, hcall⟩, hg', hs', hf'⟩ := InitcardSim.initcard_sim (env solverModule)
      Decoded.imports_length Decoded.funcs7 Decoded.type1 sh.vector
      (fun i h => by
        have := shuffle_vector_toNat sh ⟨i, h⟩
        have := cardToNat_bounds (sh.perm ⟨i, h⟩)
        simp only at *; omega)
      st1 g hg1 (by rw [hb1.2]; decide) e (by have := hP.2.2.2.2.1; simp only [heapBase] at this; omega)
      (by have := hP.2.2.2.2.2.1; rw [hlen] at this; rw [hP.1]; exact this)
      (fun i h => by
        have := hP.2.2.2.2.2.2.1 i (by rw [hlen]; exact h)
        simpa using this)
      (BitVec.ofNat 32 52)
    obtain ⟨g'', hrun'', hinv⟩ := inv1_of_initcard sh h0
    have hgg : g' = g'' := by
      have := hrun.symm.trans hrun''
      simp only [EStateM.Result.ok.injEq, true_and] at this
      exact this
    subst hgg
    refine ⟨fuel, { st1 with mem := m' }, by rw [callExport_eq "e" 9 rfl]; exact hcall,
      g', hinv, hg', ?_, hb1.1, hs'.trans hb1.2⟩
    exact Func6Iter.TablesAt.congr6 ht1 hf'
  · -- solve
    rintro ⟨g, h1, hg, ht, hb⟩ s hreach st1 e hP
    have hg1 := prep_globalsAt hP hg
    have ht1 := prep_tablesAt hP ht
    have hb1 := prep_base hP hb
    have hpk := reachableValidDepths sh s hreach
    have hs10 := pilesKings_get10_lt16 s
    have hlen : (pilesKingsFromState s).toList.length = 11 := by simp
    obtain ⟨r, g'', hrun⟩ := solve_runs h1.1 h1.2.1 hpk hs10
    have hiff := reachableAnswer sh g h1 s hreach r g'' hrun
    obtain ⟨hcode, hcor', hm, hg''⟩ := solve_frame h1.1 h1.2.1 hpk hs10 hrun
    obtain ⟨M', ⟨fuel, hC⟩, hMs, hhash, hlay, htab', -⟩ := Func6Final.solve_sim' (env solverModule) rfl
      Decoded.imports_length Decoded.import1 Decoded.type0 Decoded.type1 Decoded.type2
      Decoded.funcs0 Decoded.funcs4 Decoded.funcs6 st1 g g'' (pilesKingsFromState s) r 2164848 e.toNat 11
      hrun h1.1 hpk (hreal_of_wf h1.1) hg1 ht1 hb1.1 (by decide) le_rfl
      (by have := hP.2.2.2.2.1; simpa [heapBase] using this)
      (by have := hP.2.2.2.2.2.1; rw [hlen] at this; rw [hP.1]; exact this)
      (by rw [hb1.2]; decide) (by decide)
      (fun i h => by
        have := hP.2.2.2.2.2.2.1 i (by rw [hlen]; exact h)
        simpa using this)
    subst hg''
    rw [Wasm.ofNat32_toNat] at hC
    refine ⟨fuel, { st1 with mem := M', host := ResSim.posted st1.host ((pilesKingsFromState s).toList ++ [r]) },
      r, by rw [callExport_eq "f" 8 rfl]; exact hC,
      ⟨_, h1.set_hashmap hm hcor', globalsAt_set_hashmap hlay hhash, htab', hb1.1, hMs.trans hb1.2⟩,
      rfl, ?_⟩
    rcases hcode with h | h
    · exact Or.inr ⟨by rw [h]; rfl, hiff.1 h⟩
    · refine Or.inl ⟨by rw [h]; rfl, fun hsol => ?_⟩
      exact absurd (h.symm.trans (hiff.2 hsol)) (by decide)

end Wasm.WasmProof
