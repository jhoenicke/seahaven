import Seahaven.Wasm.SolvePre

/-!
# Func 8: the ten `cleanupPile` calls

`forcedKings &= SolverCleanupPile(i, &game)` for `i = 0 … 9`, through function 2
(`CleanupSim`), against the Lean cleanup loop `cvCleanupBody`.
-/

namespace Wasm.MidSim

open Wasm SolverLayout SolverCode8 Solver SolverSpec

theorem u8_congr {M M' : ByteArray} {a : Nat} (h : M'.get! a = M.get! a) : u8 M' a = u8 M a := by
  simp [u8, h]

theorem TablesAt.congr {M M' : ByteArray} (h : TablesAt M) (hc : ∀ a, a < 2098752 → M'.get! a = M.get! a) :
    TablesAt M' where
  bits2grlex i hi := by rw [u8_congr (hc _ (by simp [bits2grlexAddr]; omega))]; exact h.bits2grlex i hi
  grlex2bits i hi := by rw [u8_congr (hc _ (by simp [grlex2bitsAddr]; omega))]; exact h.grlex2bits i hi
  closureInfos i hi := by
    rw [u8_congr (hc _ (by simp [closureInfosAddr]; omega)),
      u8_congr (hc _ (by simp [closureInfosAddr]; omega)), u8_congr (hc _ (by simp [closureInfosAddr]; omega))]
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
    rw [u8_congr (hc _ (by simp [componentTableAddr]; omega))]; exact h.componentTable i hi

theorem LayoutAt.congr {M M' : ByteArray} {g : Globals} (h : LayoutAt M g) (hs : M'.size = M.size)
    (hc : ∀ a, a < 2098812 → M'.get! a = M.get! a) : LayoutAt M' g where
  size := by rw [hs]; exact h.size
  pos2card p d hp hd := by
    rw [u8_congr (hc _ (by simp [pos2cardAddr]; omega))]; exact h.pos2card p d hp hd
  card2pile c hc' := by rw [u8_congr (hc _ (by simp [card2pileAddr]; omega))]; exact h.card2pile c hc'
  card2depth c hc' := by rw [u8_congr (hc _ (by simp [card2depthAddr]; omega))]; exact h.card2depth c hc'

/-- One cleanup call, empty or not. -/
theorem cleanup_call {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun : env.module.funcs[0]? = some SolverCode.func2)
    (hty : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (st : Store σ) (g : Globals) (game : PosType) (P pile : Nat)
    (hg : LayoutAt st.mem g) (htab : TablesAt st.mem) (hpos : PosAt st.mem P game)
    (hP : 2098812 ≤ P) (hPs : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hpile : pile < 10)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64)
    (hd5 : (game.pileDepth[pile]'hpile).toNat ≤ 5) :
    ∃ fk game' mem', (cleanupPile (UInt32.ofNat pile)).run (g, game) = .ok fk (g, game') ∧
      Calls env 2 [.i32 (BitVec.ofNat 32 pile), .i32 (BitVec.ofNat 32 P)] st
        ([.i32 (BitVec.ofNat 32 fk.toNat)], { st with mem := mem' }) ∧
      PosAt mem' P game' ∧ mem'.size = st.mem.size ∧
      ∀ a, a < P ∨ P + 36 ≤ a → mem'.get! a = st.mem.get! a := by
  by_cases hd0 : (game.pileDepth[pile]'hpile).toNat = 0
  · exact CleanupSim.cleanup_sim_empty env himp hfun hty st g game P pile hpos hP hPs hsz hpile
      (UInt8.toNat_inj.1 (by rw [hd0]; rfl))
  · have hB := hreal pile ((game.pileDepth[pile]'hpile).toNat - 1) hpile (by omega)
    exact CleanupSim.cleanup_sim_nonempty env himp hfun hty st g game P pile hg htab hpos hP hPs hsz
      hpile hpiles _ _ rfl (by omega) hd5 rfl hB.1 hB.2

/-- `cleanupPile j` changes no other pile's depth. -/
theorem cleanup_depth_other (g : Globals) (game game' : PosType) (fk : UInt16) (pile : Nat)
    (hpile : pile < 10)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64)
    (hd5 : (game.pileDepth[pile]'hpile).toNat ≤ 5)
    (hrun : (cleanupPile (UInt32.ofNat pile)).run (g, game) = .ok fk (g, game')) :
    ∀ i (hi : i < 10), i ≠ pile → game'.pileDepth[i]'hi = game.pileDepth[i]'hi := by
  have hp : (UInt32.ofNat pile).toNat = pile := by rw [UInt32.toNat_ofNat']; omega
  have hp10 : (UInt32.ofNat pile).toNat < 10 := by rw [hp]; exact hpile
  intro i hi hne
  by_cases hd0 : (game.pileDepth[pile]'hpile).toNat = 0
  · have he := cleanupPile_empty_eq (UInt32.ofNat pile) g game hp10
      (by simp only [hp]; exact UInt8.toNat_inj.1 (by rw [hd0]; rfl))
    rw [hrun] at he
    simp only [EStateM.Result.ok.injEq, Prod.mk.injEq] at he
    rw [he.2.2]
    simp [hp, Vector.getElem_set, Ne.symm hne]
  · generalize hdd : game.pileDepth[pile]'hpile = d at hd0 hd5
    have hidx : (d - 1).toUInt32.toNat < 5 := by
      show (d - 1).toNat < 5
      rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; show 1 ≤ d.toNat; omega)]
      have : (1 : UInt8).toNat = 1 := rfl
      omega
    have hB := hreal pile (d - 1).toUInt32.toNat hpile hidx
    obtain ⟨m, f, -, -, -, -, he⟩ := cleanupPile_nonempty_eq (UInt32.ofNat pile) g game
      ((g.pos2card[pile]'hpile)[(d - 1).toUInt32.toNat]'hidx) (pileHashes[(UInt32.ofNat pile).toNat]'hp10)
      hp10 rfl (by simp only [hp, hdd]; omega) (by simp only [hp, hdd]; omega)
      (by simp only [hp, hdd]; exact hidx)
      (by simp only [hp, hdd]) (by show (SUIT _).toNat < 4; rw [SUIT_toNat]; omega)
      (by rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; exact hB.1)]
          have : (1 : UInt8).toNat = 1 := rfl
          omega)
      hpiles
    rw [hrun] at he
    simp only [EStateM.Result.ok.injEq, Prod.mk.injEq] at he
    rw [he.2.2]
    simp only [cleanupRunResult]
    split <;> (try split) <;> simp [hp, Vector.getElem_set, Ne.symm hne]

theorem funcType2 {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun : env.module.funcs[0]? = some SolverCode.func2)
    (hty : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩) :
    env.module.funcType? 2 = some ⟨[.i32, .i32], [.i32]⟩ := by
  simp [Module.funcType?, himp, hfun, hty, SolverCode.func2]

theorem and16 (a b : UInt16) :
    BitVec.ofNat 32 a.toNat &&& BitVec.ofNat 32 b.toNat = BitVec.ofNat 32 (a &&& b).toNat := by
  rw [ofNat_and_ofNat (by have := a.toNat_lt; omega) (by have := b.toNat_lt; omega), UInt16.toNat_and]

/-- The cleanup calls for piles `k … 9`, in lockstep with the Lean loop. -/
theorem calls_run {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun : env.module.funcs[0]? = some SolverCode.func2)
    (hty : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (st : Store σ) (g : Globals) (P : Nat) (hP : 2098812 ≤ P) (hsz : st.mem.size < 2 ^ 32)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64) :
    ∀ n k (M : ByteArray) (p : PosType) (r : UInt16) (ls : List Val), k + n = 10 →
      M.size = st.mem.size → P + 36 ≤ M.size → LayoutAt M g → TablesAt M → PosAt M P p →
      (∀ i (hi : i < 10), k ≤ i → (p.pileDepth[i]'hi).toNat ≤ 5) →
      ls[1]? = some (.i32 (BitVec.ofNat 32 P)) →
      ∃ r' p' M', forIn (List.range' k n) r cvCleanupBody (g, p) = .ok r' (g, p') ∧
        M'.size = M.size ∧ PosAt M' P p' ∧ (∀ a, a < P ∨ P + 36 ≤ a → M'.get! a = M.get! a) ∧
        ∀ rest R, Runs env rest ⟨{ st with mem := M' }, ls, [.i32 (BitVec.ofNat 32 r'.toNat)]⟩ R →
          Runs env ((List.range' k n).flatMap callChunk ++ rest)
            ⟨{ st with mem := M }, ls, [.i32 (BitVec.ofNat 32 r.toNat)]⟩ R := by
  intro n
  induction n with
  | zero =>
    intro k M p r ls hk _ _ _ _ _ _ _
    exact ⟨r, p, M, rfl, rfl, by assumption, fun _ _ => rfl, fun rest R hR => by simpa using hR⟩
  | succ n ih =>
    intro k M p r ls hk hMs hMP hlay htab hpos hdep hl1
    have hk10 : k < 10 := by omega
    obtain ⟨fk, game', mem', hrun, hcall, hpos', hsz', hfr⟩ := cleanup_call env himp hfun hty
      { st with mem := M } g p P k hlay htab hpos hP hMP (by rw [hMs]; exact hsz) hk10 hpiles hreal
      (hdep k hk10 (le_refl _))
    simp only at hrun hcall hpos' hsz' hfr
    have hcongr : ∀ a, a < 2098812 → mem'.get! a = M.get! a := fun a ha => hfr a (Or.inl (by omega))
    obtain ⟨r', p', M', hl, hM's, hpos'', hfr', hrest⟩ := ih (k + 1) mem' game' (r &&& fk) ls
      (by omega) (by rw [hsz', hMs]) (by rw [hsz']; exact hMP) (LayoutAt.congr hlay hsz' hcongr)
      (TablesAt.congr htab (fun a ha => hcongr a (by omega))) hpos'
      (fun i hi hki => by
        rw [cleanup_depth_other g p game' fk k hk10 hpiles hreal (hdep k hk10 (le_refl _)) hrun i hi
          (by omega)]
        exact hdep i hi (by omega))
      hl1
    refine ⟨r', p', M', ?_, by rw [hM's, hsz'], hpos'', fun a ha => by rw [hfr' a ha, hfr a ha],
      fun rest R hR => ?_⟩
    · rw [List.range'_succ, List.forIn_cons]
      simp only [cvCleanupBody, bind, EStateM.bind]
      rw [show cleanupPile (UInt32.ofNat k) (g, p) = .ok fk (g, game') from hrun]
      exact hl
    · rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
      simp only [callChunk, List.cons_append, List.nil_append]
      wstep
      wstep [hl1]
      refine Runs.cons (RunsI.call (funcType2 env himp hfun hty) hcall) ?_
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.singleton_append, List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons,
        List.drop_zero]
      wstep
      rw [and16]
      exact hrest rest R hR

theorem ffff_and (x : UInt16) : (0xffff : UInt16) &&& x = x := by
  apply UInt16.toNat_inj.1
  rw [UInt16.toNat_and, Nat.and_comm, show (0xffff : UInt16).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt]

/-- The ten cleanup calls and the reads after them (`f8mid`). -/
theorem mid_sim {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun : env.module.funcs[0]? = some SolverCode.func2)
    (hty : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (st : Store σ) (g : Globals) (F : Nat) (p0 : PosType) (ls : List Val)
    (hF : 2098800 ≤ F) (hFs : F + 48 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64)
    (hlay : LayoutAt st.mem g) (htab : TablesAt st.mem) (hpos : PosAt st.mem (F + 12) p0)
    (hdep : ∀ i (hi : i < 10), (p0.pileDepth[i]'hi).toNat ≤ 5)
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F))) (hlen : 16 < ls.length) :
    ∃ r p' M', forIn (List.range 10) (0xffff : UInt16) cvCleanupBody (g, p0) = .ok r (g, p') ∧
      M'.size = st.mem.size ∧ PosAt M' (F + 12) p' ∧
      (∀ a, a < F + 12 ∨ F + 48 ≤ a → M'.get! a = st.mem.get! a) ∧
      Runs env f8mid ⟨st, ls, []⟩
        (.normal, ⟨{ st with mem := M' },
          ((((ls.set 1 (.i32 (BitVec.ofNat 32 (F + 12)))).set 16 (.i32 (BitVec.ofNat 32 r.toNat))).set 6
            (.i32 (BitVec.ofNat 32 (readLE M' (F + 12) 4)))).set 3
            (.i32 (BitVec.ofNat 32 (M'.get! (F + 46)).toNat))),
          [.i32 (BitVec.ofNat 32 (M'.get! (F + 46)).toNat)]⟩) := by
  have hdep0 := hdep 0 (by omega)
  obtain ⟨fk0, game1, mem1, hrun0, hcall0, hpos1, hsz1, hfr1⟩ := cleanup_call env himp hfun hty
    st g p0 (F + 12) 0 hlay htab hpos (by omega) (by omega) hsz (by omega) hpiles hreal hdep0
  have hcongr : ∀ a, a < 2098812 → mem1.get! a = st.mem.get! a := fun a ha => hfr1 a (Or.inl (by omega))
  have hl1 : (ls.set 1 (.i32 (BitVec.ofNat 32 (F + 12))))[1]? = some (.i32 (BitVec.ofNat 32 (F + 12))) :=
    List.getElem?_set_self (by omega)
  obtain ⟨r, p', M', hl, hM's, hpos', hfr', hrest⟩ := calls_run env himp hfun hty st g (F + 12)
    (by omega) hsz hpiles hreal 9 1 mem1 game1 fk0 (ls.set 1 (.i32 (BitVec.ofNat 32 (F + 12)))) rfl
    hsz1 (by rw [hsz1]; omega) (LayoutAt.congr hlay hsz1 hcongr)
    (TablesAt.congr htab (fun a ha => hcongr a (by omega))) hpos1
    (fun i hi h1 => by
      rw [cleanup_depth_other g p0 game1 fk0 0 (by omega) hpiles hreal hdep0 hrun0 i hi (by omega)]
      exact hdep i hi)
    hl1
  refine ⟨r, p', M', ?_, by rw [hM's, hsz1], hpos', fun a ha => by rw [hfr' a ha, hfr1 a ha], ?_⟩
  · rw [List.range_eq_range', List.range'_succ, List.forIn_cons]
    simp only [cvCleanupBody, bind, EStateM.bind]
    rw [show cleanupPile (UInt32.ofNat 0) (g, p0) = .ok fk0 (g, game1) from hrun0]
    simp only [pure, EStateM.pure, ffff_and, Nat.zero_add]
    exact hl
  · rw [f8mid_eq]
    simp only [midHead, List.cons_append, List.nil_append, List.append_assoc]
    wstep
    wstep [hl2]
    wstep
    wstep
    have hlen1 : 1 < ls.length := by omega
    wstep [hlen1]
    refine Runs.cons (RunsI.call (funcType2 env himp hfun hty) hcall0) ?_
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.singleton_append, List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons,
      List.drop_zero]
    apply hrest
    simp only [midTail]
    have hlen3 : 3 < ls.length := by omega
    have hlen6 : 6 < ls.length := by omega
    iterate 7 wstep [List.getElem?_set_ne, List.getElem?_set_self, List.length_set, hl2, hlen,
      hlen3, hlen6]
    exact Runs.nil _

end Wasm.MidSim
