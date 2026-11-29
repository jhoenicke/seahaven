import Seahaven.Wasm.SolvePre
import Seahaven.Wasm.MidSim
import Seahaven.Wasm.ResSim
import Seahaven.ConvertSound
import Wasm.Frame
import Wasm.Det

/-!
# Func 8 (`solve`) as a whole

`solve_sim`: whenever the Lean `Solver.solve pk` returns `r`, calling the deployed
func 8 on the buffer holding `pk` terminates normally and posts exactly the 12 bytes
`pk ++ [r]` back to the host (`emscripten_worker_respond`), leaving the memo table
holding the Lean one bit for bit.  Func 6 enters through its contract
(`Func6Contract.Contract`).

The segments: `pre_sim` (prologue + suit loop) → `mid_sim` (ten `cleanupPile` calls)
→ `drain_sim` (the `busyAces` drain) → `finish_sim` (`recCheck` + table lookups, the
response, the stack pointer restored).
-/

namespace Wasm.SolveAssembly

open Wasm SolverLayout SolverCode8 Solver SolverSpec Func6Contract ResSim

set_option linter.unusedSimpArgs false

/-! ## Small tools -/

/-- The entry `i` of a locals list, `0` past its end. -/
abbrev lget (L : List Val) (i : Nat) : Val := L.getD i (.i32 0)

theorem list26 (L : List Val) (h : L.length = 26) :
    L = [lget L 0, lget L 1, lget L 2, lget L 3, lget L 4, lget L 5, lget L 6, lget L 7, lget L 8,
      lget L 9, lget L 10, lget L 11, lget L 12, lget L 13, lget L 14, lget L 15, lget L 16,
      lget L 17, lget L 18, lget L 19, lget L 20, lget L 21, lget L 22, lget L 23, lget L 24,
      lget L 25] := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h2
  interval_cases i <;> simp [lget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem lget_of {L : List Val} {i : Nat} {v : Val} (h : L[i]? = some v) : lget L i = v := by
  simp [lget, List.getD_eq_getElem?_getD, h]

theorem ByteArray_toList_loop_eq (bs : ByteArray) : ∀ n i (r : List UInt8), bs.size - i = n →
    ByteArray.toList.loop bs i r = r.reverse ++ (List.range' i n).map bs.get! := by
  intro n
  induction n with
  | zero =>
    intro i r h
    rw [ByteArray.toList.loop]
    simp [show ¬ i < bs.size by omega]
  | succ n ih =>
    intro i r h
    rw [ByteArray.toList.loop, if_pos (by omega), ih (i + 1) _ (by omega)]
    simp [List.range'_succ]

theorem ByteArray_toList_eq_map (bs : ByteArray) :
    bs.toList = (List.range bs.size).map bs.get! := by
  rw [ByteArray.toList, ByteArray_toList_loop_eq bs bs.size 0 [] (by omega), List.range_eq_range']
  simp

theorem ByteArray_extract_toList (M : ByteArray) (F n : Nat) (h : F + n ≤ M.size) :
    (M.extract F (F + n)).toList = (List.range n).map (fun j => M.get! (F + j)) := by
  rw [ByteArray_toList_eq_map, ByteArray.size_extract, show min (F + n) M.size - F = n by omega]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have h1 : j < (M.extract F (F + n)).size := by rw [ByteArray.size_extract]; omega
  rw [Wasm.ByteArray.get!_eq_getD, Wasm.ByteArray.get!_eq_getD, ByteArray.data_extract]
  have h2 : F + j < M.data.size := by have : M.size = M.data.size := rfl; omega
  rw [Array.getElem?_extract, if_pos (by simp; omega)]


theorem HashAt.congr {M M' : ByteArray} {hm : Vector UInt16 BIG_HASH_SIZE} (h : HashAt M hm)
    (hc : ∀ a, 1472 ≤ a → a < 2098624 → M'.get! a = M.get! a) : HashAt M' hm := by
  intro i hi
  rw [← h i hi]
  simp only [u16, hashmapAddr]
  exact readLE_congr (fun j hj => hc _ (by omega) (by simp [BIG_HASH_SIZE] at hi; omega))

theorem TablesAt.congr' {M M' : ByteArray} (h : TablesAt M) (hc : ∀ a, a < 1472 → M'.get! a = M.get! a) :
    TablesAt M' where
  bits2grlex i hi := by rw [MidSim.u8_congr (hc _ (by simp [bits2grlexAddr]; omega))]; exact h.bits2grlex i hi
  grlex2bits i hi := by rw [MidSim.u8_congr (hc _ (by simp [grlex2bitsAddr]; omega))]; exact h.grlex2bits i hi
  closureInfos i hi := by
    rw [MidSim.u8_congr (hc _ (by simp [closureInfosAddr]; omega)),
      MidSim.u8_congr (hc _ (by simp [closureInfosAddr]; omega)), MidSim.u8_congr (hc _ (by simp [closureInfosAddr]; omega))]
    exact h.closureInfos i hi
  subsetTable i hi := by
    rw [show u16 M' (subsetTableAddr + 2 * i) = u16 M (subsetTableAddr + 2 * i) from
      readLE_congr (fun j hj => hc _ (by simp [subsetTableAddr]; omega))]
    exact h.subsetTable i hi
  pileHashes i hi := by
    rw [show u32 M' (pileHashesAddr + 4 * i) = u32 M (pileHashesAddr + 4 * i) from
      readLE_congr (fun j hj => hc _ (by simp [pileHashesAddr]; omega))]
    exact h.pileHashes i hi
  kingOnPileMap i hi := by
    rw [show u16 M' (kingOnPileMapAddr + 2 * i) = u16 M (kingOnPileMapAddr + 2 * i) from
      readLE_congr (fun j hj => hc _ (by simp [kingOnPileMapAddr]; omega))]
    exact h.kingOnPileMap i hi
  componentTable i hi := by
    rw [MidSim.u8_congr (hc _ (by simp [componentTableAddr]; omega))]; exact h.componentTable i hi

theorem LayoutAt.congr' {M M' : ByteArray} {g : Globals} (h : LayoutAt M g) (hs : M'.size = M.size)
    (hc : ∀ a, 2098624 ≤ a → a < 2098802 → M'.get! a = M.get! a) : LayoutAt M' g where
  size := by rw [hs]; exact h.size
  pos2card p d hp hd := by
    rw [MidSim.u8_congr (hc _ (by simp only [pos2cardAddr]; omega) (by simp only [pos2cardAddr]; omega))]
    exact h.pos2card p d hp hd
  card2pile c hc' := by
    rw [MidSim.u8_congr (hc _ (by simp only [card2pileAddr]; omega) (by simp only [card2pileAddr]; omega))]
    exact h.card2pile c hc'
  card2depth c hc' := by
    rw [MidSim.u8_congr (hc _ (by simp only [card2depthAddr]; omega) (by simp only [card2depthAddr]; omega))]
    exact h.card2depth c hc'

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

/-! ## The whole function -/

/-- The 12 response bytes, as the list `pk ++ [r]`. -/
theorem response_eq (M : ByteArray) (F : Nat) (pk : Vector UInt8 11) (r : UInt8)
    (hF : F + 12 ≤ M.size) (hb : ∀ k (hk : k < 11), M.get! (F + k) = pk[k]) (hr : M.get! (F + 11) = r) :
    (M.extract F (F + 12)).toList = pk.toList ++ [r] := by
  rw [ByteArray_extract_toList M F 12 hF]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  by_cases hi : i < 11
  · rw [List.getElem_append_left (by simpa using hi), hb i hi]; simp
  · have : i = 11 := by omega
    subst this
    rw [List.getElem_append_right (by simp)]; simp [hr]

/-- **Func 8 against `Solver.solve`.**  If the Lean `solve pk` returns `r` (in state
`g''`), calling func 8 on the 11-byte buffer at `e` holding `pk` terminates normally,
posts the 12 bytes `pk ++ [r]` to the host, restores the stack pointer, leaves the memo
table holding `g''.hashmap` bit for bit and the deal arrays and constant tables in
place, and changes no byte outside the memo table, `hit`/`miss`, and the shadow stack
below `SP`. -/
theorem solve_sim (env : Env Emscripten.HostState) (hc : Contract env)
    (hhost : env.host = Emscripten.host env.module) (himp : env.module.imports.length = 2)
    (hi1 : env.module.imports[1]? = some ⟨"a", "b", 1⟩)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (hty1 : env.module.types[1]? = some ⟨[.i32, .i32], []⟩)
    (hty2 : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (hfun2 : env.module.funcs[0]? = some SolverCode.func2)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hfun8 : env.module.funcs[6]? = some SolverCode.func8)
    (st : Store Emscripten.HostState) (g g'' : Globals) (pk : Vector UInt8 11) (r : UInt8)
    (SP e len : Nat)
    (H : (solve pk).run g = .ok r g'')
    (hwf : WellFormedLayout g) (hpk : ValidDepths pk)
    (hreal : ∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g.pos2card[q]'hq)[dd]'hd).toNat < 64)
    (hglob : GlobalsAt st.mem g) (htab : TablesAt st.mem)
    (hSPg : st.globals = #[.i32 (BitVec.ofNat 32 SP)])
    (hSP : 2101896 ≤ SP) (hSP2 : SP ≤ 2164848) (he : SP ≤ e) (he2 : e + 11 ≤ st.mem.size)
    (hsz : st.mem.size < 2 ^ 32) (hlen : len < 2 ^ 32)
    (hpkM : ∀ i (hi : i < 11), st.mem.get! (e + i) = pk[i]) :
    ∃ M' : ByteArray,
      Calls env 8 [.i32 (BitVec.ofNat 32 e), .i32 (BitVec.ofNat 32 len)] st
        ([], { st with mem := M', host := posted st.host (pk.toList ++ [r]) }) ∧
      M'.size = st.mem.size ∧ HashAt M' g''.hashmap ∧ LayoutAt M' g ∧ TablesAt M' ∧
      ∀ a, a < 1472 ∨ (2098624 ≤ a ∧ a < 2098804) ∨ (2098812 ≤ a ∧ a < 2099400) ∨ SP ≤ a →
        M'.get! a = st.mem.get! a := by
  -- the Lean side: the conversion's three loops, and what `solve` does with their result
  have hcount : CvCountBound g pk := cvCountBound g hwf pk hpk
  obtain ⟨fk1, q1, hrun1, hq1⟩ :=
    cvCleanupLoop_run g hwf 10 0 rfl 0xffff (convertPre g pk) (convertPre_mergedUpTo_zero g pk hwf hpk)
  have hmerged : SolverInvMerged g q1 := mergedUpTo_ten_iff.mp hq1
  obtain ⟨fk2, q2, hrun2, hcan, hle⟩ := drain_canonical g q1 fk1 hwf hmerged
  have hconv : (convertFromPilesKings pk).run (g, emptyPosType) = .ok fk2 (g, q2) := by
    show Solver.convertFromPilesKings pk (g, emptyPosType) = _
    rw [convert_run_eq g hwf pk emptyPosType hpk hcount]
    show (forIn (List.range 10) (0xffff : UInt16) cvCleanupBody >>= fun fk =>
        Lean.Loop.forIn Lean.Loop.mk fk drainBody >>= fun r => pure r) (g, convertPre g pk) = _
    simp only [bind, EStateM.bind, pure, EStateM.pure,
      show List.range 10 = List.range' 0 10 from by rw [List.range_eq_range'], hrun1, hrun2]
  have H' : (if q2.hash == 0 then (pure 0 : EStateM Error Globals UInt8) else resTail pk fk2 q2).run g =
      .ok r g'' := by
    rw [solve_eq] at H
    simp only [EStateM.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at H hconv
    rw [hconv] at H
    simpa only [set, EStateM.set, bind, EStateM.bind, EStateM.run] using H
  -- segment 1: prologue and suit loop
  have hstk : stackTop = 2164848 := rfl
  have hMs0 : 2164848 ≤ st.mem.size := hglob.size
  obtain ⟨M1, ls1, R1, hpos1, hM1s, hl1len, hl1_0, hl1_2, hl1_4, hl1_13, hl1_15, hM1f, hres1⟩ :=
    SolvePre.pre_sim env st g pk SP e len hglob hwf (by omega) hSP2 he he2 hsz hlen hpkM hpk hcount
  have hst : st = { st with globals := #[.i32 (BitVec.ofNat 32 SP)] } := by
    cases st; simp only at hSPg; subst hSPg; rfl
  rw [← hst] at R1
  -- what segment 1 leaves below the frame
  have hlow1 : ∀ a, a < 2098804 → M1.get! a = st.mem.get! a := fun a ha => hM1f a (Or.inl (by omega)) (Or.inl ha)
  have hlay1 : LayoutAt M1 g := LayoutAt.congr' hglob.layout hM1s (fun a _ ha => hlow1 a (by omega))
  have htab1 : TablesAt M1 := MidSim.TablesAt.congr htab (fun a ha => hlow1 a (by omega))
  -- segment 2: the ten cleanupPile calls
  have hpiles := hwf.card2pile_lt
  have hdep : ∀ i (hi : i < 10), ((convertPre g pk).pileDepth[i]'hi).toNat ≤ 5 := fun i hi => by
    have := hpk ⟨i, hi⟩
    simpa [convertPre, cvDepths, Vector.getElem_ofFn, Vector.get] using this
  obtain ⟨r1, p1, M2, hfor, hM2s, hpos2, hM2f, R2⟩ := MidSim.mid_sim env himp hfun2 hty2
    { st with mem := M1, globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] } g (SP - 48) (convertPre g pk) ls1
    (by omega) (by simp only; omega) (by simp only; omega) hpiles hreal hlay1 htab1 hpos1 hdep hl1_2
    (by omega)
  have hfor' : forIn (List.range' 0 10) (0xffff : UInt16) cvCleanupBody (g, convertPre g pk) =
      .ok r1 (g, p1) := by rw [← List.range_eq_range']; exact hfor
  rw [hrun1] at hfor'
  simp only [EStateM.Result.ok.injEq, Prod.mk.injEq, true_and] at hfor'
  obtain ⟨rfl, rfl⟩ := hfor'
  -- segment 3: the drain, entered with the locals in `drain_sim`'s explicit form
  have hlay2 : LayoutAt M2 g := LayoutAt.congr' hlay1 hM2s (fun a _ ha => hM2f a (Or.inl (by omega)))
  have htab2 : TablesAt M2 := MidSim.TablesAt.congr htab1 (fun a ha => hM2f a (Or.inl (by omega)))
  have hbusy : (M2.get! (SP - 48 + 46)).toNat = q1.busyAces.toNat := by
    have := hpos2.busyAces; simp only [u8, readLE_one] at this
    rw [show SP - 48 + 46 = SP - 48 + 12 + 34 by omega]; exact this
  have hhash : readLE M2 (SP - 48 + 12) 4 = q1.hash.toNat := hpos2.hash
  have hcd5 : ∀ i (h : i < 64), 1 ≤ i % 16 → i % 16 ≤ 13 → (g.card2depth[i]'h).toNat ≤ 5 := by
    intro i h h1 h2
    have hr : ∀ i, i < 64 → 1 ≤ i % 16 → i % 16 ≤ 13 → IsRealCard (UInt8.ofNat i) := by decide
    have := hwf.depth_le (UInt8.ofNat i) (hr i h h1 h2)
    simpa [cardDepth, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show i < 256 by omega), h, Vector.get] using this
  generalize hL2 : ((((ls1.set 1 (.i32 (BitVec.ofNat 32 (SP - 48 + 12)))).set 16
      (.i32 (BitVec.ofNat 32 fk1.toNat))).set 6 (.i32 (BitVec.ofNat 32 (readLE M2 (SP - 48 + 12) 4)))).set 3
      (.i32 (BitVec.ofNat 32 (M2.get! (SP - 48 + 46)).toNat))) = L2 at R2
  have hlen2 : L2.length = 26 := by rw [← hL2]; simp [hl1len]
  have e2 : lget L2 2 = .i32 (BitVec.ofNat 32 (SP - 48)) := lget_of (by rw [← hL2]; simp [hl1_2])
  have e3 : lget L2 3 = .i32 (BitVec.ofNat 32 q1.busyAces.toNat) := lget_of (by
    rw [← hL2, hbusy]; simp [hl1len])
  have e4 : lget L2 4 = .i32 (BitVec.ofNat 32 (SP - 48 + 16)) := lget_of (by rw [← hL2]; simp [hl1_4])
  have e6 : lget L2 6 = .i32 q1.hash.toBitVec := lget_of (by
    rw [← hL2, hhash]; simp [hl1len])
  have e13 : lget L2 13 = .i32 (BitVec.ofNat 32 (SP - 48 + 36)) := lget_of (by rw [← hL2]; simp [hl1_13])
  have e15 : lget L2 15 = .i32 (BitVec.ofNat 32 (SP - 48 + 40)) := lget_of (by rw [← hL2]; simp [hl1_15])
  have e16 : lget L2 16 = .i32 (BitVec.ofNat 32 fk1.toNat) := lget_of (by rw [← hL2]; simp [hl1len])
  have e0 : lget L2 0 = .i32 (BitVec.ofNat 32 e) := lget_of (by rw [← hL2]; simp [hl1_0])
  rw [list26 L2 hlen2, e2, e3, e4, e6, e13, e15, e16, hbusy] at R2
  obtain ⟨M3, ls3, hsF1, hsF2, hmerged3, hM3s, hM3f, hpos3, hl3len, hl3_0, hl3_2, hl3_6, hl3_16, R3⟩ :=
    DrainLoop.drain_sim env { st with globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] } g (SP - 48) hwf
      (by omega) hsz hpiles hreal hcd5 q1 fk1 M2 (lget L2 0) (lget L2 1) (lget L2 5) (lget L2 7) (lget L2 8)
      (lget L2 9) (lget L2 10) (lget L2 11) (lget L2 12) (lget L2 14) (lget L2 17) (lget L2 18)
      (lget L2 19) (lget L2 20) (lget L2 21) (lget L2 22) (lget L2 23) (lget L2 24) (lget L2 25)
      fk2 (g, q2) hmerged (by rw [hM2s, hM1s]) (by rw [hM2s]; show SP - 48 + 48 ≤ M1.size; omega) hlay2 htab2 hpos2 hrun2
  rw [e0] at hl3_0
  -- segment 4: recCheck, the response, the stack pointer
  have hM3s' : M3.size = st.mem.size := by rw [hM3s, hM2s, hM1s]
  have hlay3 : LayoutAt M3 g := LayoutAt.congr' hlay2 hM3s (fun a _ ha => hM3f a (Or.inl (by omega)))
  have htab3 : TablesAt M3 := MidSim.TablesAt.congr htab2 (fun a ha => hM3f a (Or.inl (by omega)))
  have hdown : ∀ a, a < 2098804 ∨ (2098812 ≤ a ∧ a < SP - 48) ∨ SP ≤ a → M3.get! a = st.mem.get! a :=
    fun a ha => by
      rw [hM3f a (by omega), hM2f a (by omega)]
      exact hM1f a (by omega) (by omega)
  have hhash3 : HashAt M3 g.hashmap :=
    HashAt.congr (fun i hi => hglob.hashmap i hi) (fun a h1 h2 => hdown a (by omega))
  have hn : DepthSum q2 < 51 := by have := depthSum_le hcan.toSolverInvMerged; omega
  obtain ⟨M4, ls4, R4, hM4s, hhash4, hM4f⟩ := finish_sim env hc hhost himp hfun6 hty0 1 hi1 hty1 st M3 g g''
    q2 pk fk2 r 51 (SP - 48) e ls3 H' hwf hcan hreal hn (by omega) (by rw [hstk]; omega)
    (by rw [hM3s', hstk]; omega) (by omega) hlay3 htab3 hhash3 hpos3 (by omega) (by omega)
    (by rw [hdown _ (by omega), hpkM 10 (by omega)]) hl3len hl3_0 hl3_2 hl3_6 hl3_16
  -- the final memory
  have hW : ∀ a, (a < 1472 ∨ (2098624 ≤ a ∧ a < 2098804) ∨ (2098812 ≤ a ∧ a < 2099400) ∨ SP - 48 ≤ a) →
      ¬ F6Writable (SP - 48) 51 a := fun a ha => by
    simp only [F6Writable, hashmapAddr, hitAddr, missAddr, BIG_HASH_SIZE]
    omega
  have hM5 : ∀ a, a ≠ SP - 48 + 11 → (M4.set! (SP - 48 + 11) r).get! a = M4.get! a :=
    fun a ha => ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha)
  have hM4s' : M4.size = st.mem.size := by rw [hM4s, hM3s']
  have hbytes : ∀ k (hk : k < 11), (M4.set! (SP - 48 + 11) r).get! (SP - 48 + k) = pk[k] := fun k hk => by
    rw [hM5 _ (by omega), hM4f _ (hW _ (by omega)), hM3f _ (Or.inl (by omega)),
      hM2f _ (Or.inl (by omega)), hres1 k hk]
  have hlast : (M4.set! (SP - 48 + 11) r).get! (SP - 48 + 11) = r :=
    ByteArray.get!_set!_same _ _ _ (by omega)
  have hresp := response_eq (M4.set! (SP - 48 + 11) r) (SP - 48) pk r
    (by rw [ByteArray.size_set!]; omega) hbytes hlast
  rw [hresp] at R4
  refine ⟨M4.set! (SP - 48 + 11) r, ?_, by rw [ByteArray.size_set!, hM4s'], ?_, ?_, ?_, ?_⟩
  · -- the call
    have hbody := SolverCode8.func8_body
    have hloc : SolverCode.func8.locals.map ValType.default = List.replicate 24 (Val.i32 0) := rfl
    have hC := Calls.func (env := env) (fi := 8) (args := [.i32 (BitVec.ofNat 32 e), .i32 (BitVec.ofNat 32 len)])
      (st := st) (ft := ⟨[.i32, .i32], []⟩) (by omega) (by rw [himp]; exact hfun8) hty1
      (by
        rw [hbody, hloc]
        rw [show f8pro ++ [.loop .empty f8suit] ++ f8mid ++ [.if_ .empty f8drain []] ++ f8mid2 ++
            [.if_ (.val .i32) f8resT f8resE] ++ f8tail = (f8pro ++ [.loop .empty f8suit]) ++ (f8mid ++
            ([.if_ .empty f8drain []] ++ (f8mid2 ++ [.if_ (.val .i32) f8resT f8resE] ++ f8tail))) by
          simp only [List.append_assoc]]
        exact Runs.append R1 (Runs.append R2 (Runs.append R3 R4)))
    rw [show SP - 48 + 48 = SP by omega] at hC
    simp only [List.length_nil, List.take_zero, List.reverse_nil] at hC
    have hst' : ∀ (m : ByteArray) (h : Emscripten.HostState),
        ({ st with mem := m, globals := #[.i32 (BitVec.ofNat 32 SP)], host := h } : Store Emscripten.HostState) =
        { st with mem := m, host := h } := fun m h => by rw [← hSPg]
    rw [hst'] at hC
    exact hC
  · exact HashAt.congr hhash4 (fun a h1 h2 => hM5 a (by omega))
  · exact LayoutAt.congr' hlay3 (by rw [ByteArray.size_set!, hM4s, hM3s'])
      (fun a h1 ha => by rw [hM5 a (by omega), hM4f a (hW a (by omega))])
  · exact TablesAt.congr' htab3 (fun a ha => by rw [hM5 a (by omega), hM4f a (hW a (by omega))])
  · intro a ha
    rw [hM5 a (by omega), hM4f a (hW a (by omega))]
    exact hdown a (by omega)

/-- **Every terminating run of func 8 answers `pk ++ [r]`.**  With the same hypotheses
as `solve_sim`: whatever fuel the interpreter is given, if the call to func 8 returns at
all, it returns no values and its last response to the host is `pk ++ [r]`, where `r` is
what the Lean `solve pk` returns (`Calls.det` against the run `solve_sim` builds). -/
theorem solve_response (env : Env Emscripten.HostState) (hc : Contract env)
    (hhost : env.host = Emscripten.host env.module) (himp : env.module.imports.length = 2)
    (hi1 : env.module.imports[1]? = some ⟨"a", "b", 1⟩)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (hty1 : env.module.types[1]? = some ⟨[.i32, .i32], []⟩)
    (hty2 : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (hfun2 : env.module.funcs[0]? = some SolverCode.func2)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hfun8 : env.module.funcs[6]? = some SolverCode.func8)
    (st : Store Emscripten.HostState) (g g'' : Globals) (pk : Vector UInt8 11) (r : UInt8)
    (SP e len : Nat)
    (H : (solve pk).run g = .ok r g'')
    (hwf : WellFormedLayout g) (hpk : ValidDepths pk)
    (hreal : ∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g.pos2card[q]'hq)[dd]'hd).toNat < 64)
    (hglob : GlobalsAt st.mem g) (htab : TablesAt st.mem)
    (hSPg : st.globals = #[.i32 (BitVec.ofNat 32 SP)])
    (hSP : 2101896 ≤ SP) (hSP2 : SP ≤ 2164848) (he : SP ≤ e) (he2 : e + 11 ≤ st.mem.size)
    (hsz : st.mem.size < 2 ^ 32) (hlen : len < 2 ^ 32)
    (hpkM : ∀ i (hi : i < 11), st.mem.get! (e + i) = pk[i])
    (f : Nat) (res : List Val) (st' : Store Emscripten.HostState)
    (hrun : invoke env f 8 [.i32 (BitVec.ofNat 32 e), .i32 (BitVec.ofNat 32 len)] st = .ok (res, st')) :
    res = [] ∧ st'.globals = st.globals ∧
      st'.host.responses = (pk.toList ++ [r]) :: st.host.responses := by
  obtain ⟨M', hC, -⟩ := solve_sim env hc hhost himp hi1 hty0 hty1 hty2 hfun2 hfun6 hfun8 st g g'' pk r
    SP e len H hwf hpk hreal hglob htab hSPg hSP hSP2 he he2 hsz hlen hpkM
  have := Calls.invoke_eq env hC hrun
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨rfl, rfl, rfl⟩

end Wasm.SolveAssembly
