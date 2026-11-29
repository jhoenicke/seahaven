import Seahaven.Wasm.Func6KS
import Seahaven.SoundnessSkeleton

/-!
# Func 6: from the memo miss to `kingInfo`

* `miss_sim`: `f6miss` (count the miss, zero `possibleKings`, load the closure info);
* `ks_lean`: what Lean's `computeKingSpaces` returns, bit by bit (from `outerLoop_ok`);
* `space_eq`: the space the code computes is `blockSpace`;
* `ks_sim`: after `f6miss` and the `computeKingSpaces` loop the frame bytes `F+40 … F+45`
  hold `kingInfo.possibleKings`.
-/

namespace Wasm.Func6Prologue

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry Func6KS

set_option maxHeartbeats 1000000 in
theorem miss_sim {σ} (env : Env σ) (st : Store σ) (P F : Nat) (p : PosType) (w : Nat)
    (hpos : PosAt st.mem P p) (htab : TablesAt st.mem) (hfp : p.freePiles.toNat < 11)
    (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) (hbig : 2098812 ≤ st.mem.size)
    (hF : F + 48 ≤ st.mem.size) (hF0 : 2100000 ≤ F) (hFP : F + 46 ≤ P) :
    ∃ (M1 : ByteArray) (L2 : List Val),
      Runs env f6miss ⟨st, ((L0 P F).set 1 (.i32 p.hash.toBitVec)).set 4 (.i32 (BitVec.ofNat 32 w)), []⟩
        (.normal, ⟨{ st with mem := M1 }, L2, []⟩) ∧
      M1.size = st.mem.size ∧ (∀ c, c < 6 → M1.get! (F + 40 + c) = 0) ∧
      (∀ a, (a < missAddr ∨ missAddr + 4 ≤ a) → (a < F + 40 ∨ F + 46 ≤ a) → M1.get! a = st.mem.get! a) ∧
      L2.length = 35 ∧ L2[0]? = some (.i32 (BitVec.ofNat 32 P)) ∧ L2[2]? = some (.i32 (BitVec.ofNat 32 F)) ∧
      L2[4]? = some (.i32 (BitVec.ofNat 32 p.usedSpace.toNat)) ∧ L2[8]? = some (.i32 0#32) ∧
      L2[10]? = some (.i32 (BitVec.ofNat 32 (closureInfos[p.freePiles.toNat]).numBits.toNat)) ∧
      L2[11]? = some (.i32 (BitVec.ofNat 32 (1344 + (closureInfos[p.freePiles.toNat]).shiftValue.toNat))) ∧
      L2[13]? = some (.i32 (BitVec.ofNat 32 p.usedSpace.toNat - 13#32)) ∧
      L2[15]? = some (.i32 (BitVec.ofNat 32 p.freePiles.toNat)) ∧
      L2[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))) ∧
      L2[26]? = some (.i32 (BitVec.ofNat 32 (closureInfos[p.freePiles.toNat]).shiftValue.toNat)) ∧
      L2[9]? = some (.i32 (BitVec.ofNat 32 (1040 + 3 * p.freePiles.toNat))) := by
  have hus := hpos.usedSpace
  have hfpm := hpos.freePiles
  simp only [u8, readLE_one] at hus hfpm
  have hci := htab.closureInfos _ hfp
  simp only [u8, readLE_one, closureInfosAddr] at hci
  have hsv : (st.mem.get! (p.freePiles.toNat * 3 + 1040)).toNat =
      (closureInfos[p.freePiles.toNat]).shiftValue.toNat := by rw [← hci.1]; congr 2; omega
  have hnb : (st.mem.get! (p.freePiles.toNat * 3 + 1040 + 1)).toNat =
      (closureInfos[p.freePiles.toNat]).numBits.toNat := by rw [← hci.2.1]; congr 2; omega
  generalize (closureInfos[p.freePiles.toNat]).shiftValue.toNat = sv at hsv ⊢
  generalize (closureInfos[p.freePiles.toNat]).numBits.toNat = nb at hnb ⊢
  clear hci
  generalize hfpv : p.freePiles.toNat = fp at hsv hnb hfpm hfp ⊢
  have hmod : (fp * 3 + 1040) % 4294967296 = fp * 3 + 1040 := by omega
  refine ⟨?mem, ?locs, ?run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case run =>
    simp only [f6miss, L0]
    wstep
    wstep [hfpm]
    iterate 13 wstep
    iterate 4 wstep
    iterate 6 wstep
    wstep [hsv]
    iterate 4 wstep
    wstep [hus]
    iterate 4 wstep
    wstep [hnb]
    wstep [hnb]
    wstep
    wstep
    exact Runs.nil _
  · simp
  · intro c hc
    have hs1 : (writeLE st.mem 2098808 4 ((readLE st.mem 2098808 4 + 1) % 4294967296)).size = st.mem.size :=
      writeLE_size _ _ _ _
    by_cases h4 : c < 4
    · rw [writeLE_get!_outside (by omega)]
      have := writeLE_get!_inside (m := writeLE st.mem 2098808 4 ((readLE st.mem 2098808 4 + 1) % 4294967296))
        (a := F + 40) (n := 4) (v := 0) (k := c) h4 (by rw [hs1]; omega)
      rw [this]; simp
    · have := writeLE_get!_inside (m := writeLE (writeLE st.mem 2098808 4 ((readLE st.mem 2098808 4 + 1) % 4294967296)) (F + 40) 4 0)
        (a := F + 44) (n := 2) (v := 0) (k := c - 4) (by omega) (by rw [writeLE_size, hs1]; omega)
      rw [show F + 40 + c = F + 44 + (c - 4) by omega, this]; simp
  · intro a h1 h2
    simp only [missAddr] at h1
    rw [writeLE_get!_outside (by omega), writeLE_get!_outside (by omega), writeLE_get!_outside (by omega)]
  all_goals simp [hus, hnb, z]
  · rw [Nat.add_comm]
  · rw [Nat.add_comm, Nat.mul_comm]

theorem bit_bridge (kb : UInt8) (s : Nat) (hs : s < 4) :
    ((kb &&& ((1 : UInt8) <<< UInt8.ofNat s) == 0) = true) ↔ kb.toNat &&& 2 ^ s = 0 := by
  have h1 : ((1 : UInt8) <<< UInt8.ofNat s).toNat = 2 ^ s := by
    interval_cases s <;> decide
  rw [beq_iff_eq, ← UInt8.toNat_inj, UInt8.toNat_and, h1]
  simp

theorem ks_lean {g g' : Globals} {p : PosType} {ki : KingInfo} (hwf : WellFormedLayout g)
    (hb : SolverInvBase g p)
    (hki : EStateM.run (computeKingSpaces (closureInfoOf p).shiftValue (closureInfoOf p).numBits p) g
      = .ok ki g') :
    g' = g ∧ (∀ b, b < (closureInfoOf p).numBits.toNat → -1 ≤ (blockSpace (closureInfoOf p).shiftValue p b).toInt) ∧
    ∀ (c : Fin 6) (b : Nat), b < 8 → ((ki.possibleKings.get c).toNat.testBit b = true ↔
      (b < (closureInfoOf p).numBits.toNat ∧ (c.val : Int) ≤ 4 - (blockSpace (closureInfoOf p).shiftValue p b).toInt)) := by
  have hfits : (closureInfoOf p).shiftValue.toNat + (closureInfoOf p).numBits.toNat ≤ 16 := by
    unfold closureInfoOf; exact closureInfo_shift_add_numBits _
  have hnb : (closureInfoOf p).numBits.toNat ≤ 6 := by
    unfold closureInfoOf
    have hh : ∀ f : Fin 11, (closureInfos.get f).numBits.toNat ≤ 6 := by decide
    exact hh _
  have hsp : ∀ b, b < (closureInfoOf p).numBits.toNat → -1 ≤ (blockSpace (closureInfoOf p).shiftValue p b).toInt :=
    fun i hi => by
      rw [blockSpace_toInt_eq p hb _ i (by omega)]
      have := kingRefund_le_usedSpace hwf hb
        ⟨min ((closureInfoOf p).shiftValue.toNat + i) 15, by omega⟩
      omega
  obtain ⟨res, hres, hchar⟩ := outerLoop_ok (closureInfoOf p).shiftValue p g
    (List.range (closureInfoOf p).numBits.toNat) { possibleKings := mkVector 6 0 }
    (fun i hi => by
      rw [List.mem_range] at hi
      rw [cfgIdx_eq _ _ (by omega)]
      omega)
    (fun i hi => by rw [List.mem_range] at hi; omega)
    (fun i hi => by rw [List.mem_range] at hi; exact hsp i hi)
  have hrun : EStateM.run (computeKingSpaces (closureInfoOf p).shiftValue (closureInfoOf p).numBits p) g
      = .ok res g := by
    rw [kingSpaces_eq_explicit]
    simp only [kingSpacesExplicit, EStateM.run, hres]
  rw [hrun] at hki
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hki
  refine ⟨rfl, hsp, fun c b hb8 => ?_⟩
  rw [hchar c b hb8, List.mem_range]
  have hz : ((mkVector 6 (0 : UInt8)).get c).toNat.testBit b = false := by
    rw [show ((mkVector 6 (0 : UInt8)).get c = 0) from by fin_cases c <;> rfl]
    simp
  simp [hz]

theorem refund_eq (p : PosType) (kb : UInt8) (s : Nat) (hs : s < 4)
    (hV : (VALUE (p.kings.get ⟨s, hs⟩)).toNat ≤ 13) :
    refundW kb.toNat s ((p.kings.get ⟨s, hs⟩).toNat % 16) = refundInt p kb ⟨s, hs⟩ := by
  rw [refundW, refundInt, VALUE_toNat] at *
  by_cases h : kb.toNat &&& 2 ^ s = 0
  · rw [if_pos h, if_pos ((bit_bridge kb s hs).2 h)]
    omega
  · rw [if_neg h, if_neg (fun h' => h ((bit_bridge kb s hs).1 h'))]

theorem space_eq {g : Globals} {p : PosType} (hb : SolverInvBase g p) (M : ByteArray) (P : Nat)
    (hpos : PosAt M P p) (htab : TablesAt M) (sv : UInt8) (b : Nat) (hsb : sv.toNat + b ≤ 15) :
    spaceW p.usedSpace.toNat (M.get! (b + (1344 + sv.toNat))).toNat
      ((M.get! (P + 28)).toNat % 16) ((M.get! (P + 29)).toNat % 16)
      ((M.get! (P + 30)).toNat % 16) ((M.get! (P + 31)).toNat % 16) = (blockSpace sv p b).toInt := by
  have hval : ∀ su : Fin 4, (VALUE (p.kings.get su)).toNat ≤ 13 :=
    fun su => (hb.aces_kings_valid su).2.2.2.1
  have hk : ∀ s (hs : s < 4), (M.get! (P + 28 + s)).toNat = (p.kings.get ⟨s, hs⟩).toNat := fun s hs => by
    have := hpos.kings s hs; simp only [u8, readLE_one] at this; exact this
  have hkb : (M.get! (b + (1344 + sv.toNat))) = blockBitmap sv b := by
    have := htab.grlex2bits (sv.toNat + b) (by omega)
    simp only [u8, readLE_one, grlex2bitsAddr] at this
    rw [blockBitmap_eq_grlex sv b hsb]
    apply UInt8.toNat_inj.1
    rw [show b + (1344 + sv.toNat) = 1344 + (sv.toNat + b) by omega, this]
    simp [Vector.get, show min (sv.toNat + b) 15 = sv.toNat + b by omega]
  rw [blockSpace, effSpace_toInt, hkb, show P + 28 = P + 28 + 0 from rfl, hk 0 (by decide),
    show P + 29 = P + 28 + 1 from rfl, hk 1 (by decide), show P + 30 = P + 28 + 2 from rfl, hk 2 (by decide),
    show P + 31 = P + 28 + 3 from rfl, hk 3 (by decide)]
  simp only [spaceW]
  rw [refund_eq p _ 0 (by decide) (hval _), refund_eq p _ 1 (by decide) (hval _),
    refund_eq p _ 2 (by decide) (hval _), refund_eq p _ 3 (by decide) (hval _)]
  rfl

theorem closureInfos_eq {p : PosType} (hfp : p.freePiles.toNat < 11) :
    closureInfos[p.freePiles.toNat] = closureInfoOf p := by
  simp [closureInfoOf, Vector.get, Nat.min_eq_left (show p.freePiles.toNat ≤ 10 by omega)]

theorem byte_eq_of_testBit (x y : UInt8) (h : ∀ b, b < 8 → (x.toNat.testBit b = true ↔ y.toNat.testBit b = true)) :
    x = y := by
  apply UInt8.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 8
  · have := h b hb
    cases hx : x.toNat.testBit b <;> cases hy : y.toNat.testBit b <;> simp_all
  · have hx := x.toNat_lt; have hy := y.toNat_lt
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (by
      calc 2 ^ 8 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ b := rfl)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem ks_sim {σ} (env : Env σ) (st : Store σ) (P F : Nat) (g g' : Globals) (p : PosType) (ki : KingInfo)
    (w : Nat) (hwf : WellFormedLayout g) (hb : SolverInvBase g p) (hfp : p.freePiles.toNat < 11)
    (hki : EStateM.run (computeKingSpaces (closureInfoOf p).shiftValue (closureInfoOf p).numBits p) g
      = .ok ki g')
    (hpos : PosAt st.mem P p) (htab : TablesAt st.mem)
    (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) (hbig : 2098812 ≤ st.mem.size)
    (hF : F + 48 ≤ st.mem.size) (hF0 : 2100000 ≤ F) (hFP : F + 46 ≤ P) :
    g' = g ∧ ∃ (M2 : ByteArray) (L3 : List Val),
      Runs env (f6miss ++ [.loop .empty f6ksBody])
        ⟨st, ((L0 P F).set 1 (.i32 p.hash.toBitVec)).set 4 (.i32 (BitVec.ofNat 32 w)), []⟩
        (.normal, ⟨{ st with mem := M2 }, L3, []⟩) ∧
      M2.size = st.mem.size ∧
      (∀ c (hc : c < 6), M2.get! (F + 40 + c) = ki.possibleKings.get ⟨c, hc⟩) ∧
      (∀ a, (a < missAddr ∨ missAddr + 4 ≤ a) → (a < F + 40 ∨ F + 46 ≤ a) → M2.get! a = st.mem.get! a) ∧
      L3.length = 35 ∧ L3[0]? = some (.i32 (BitVec.ofNat 32 P)) ∧ L3[2]? = some (.i32 (BitVec.ofNat 32 F)) ∧
      L3[4]? = some (.i32 (BitVec.ofNat 32 p.usedSpace.toNat)) ∧
      L3[10]? = some (.i32 (BitVec.ofNat 32 (closureInfoOf p).numBits.toNat)) ∧
      L3[11]? = some (.i32 (BitVec.ofNat 32 (1344 + (closureInfoOf p).shiftValue.toNat))) ∧
      L3[13]? = some (.i32 (BitVec.ofNat 32 p.usedSpace.toNat - 13#32)) ∧
      L3[15]? = some (.i32 (BitVec.ofNat 32 p.freePiles.toNat)) ∧
      L3[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))) ∧
      L3[26]? = some (.i32 (BitVec.ofNat 32 (closureInfoOf p).shiftValue.toNat)) ∧
      L3[9]? = some (.i32 (BitVec.ofNat 32 (1040 + 3 * p.freePiles.toNat))) := by
  obtain ⟨hg, hsp, hchar⟩ := ks_lean hwf hb hki
  refine ⟨hg, ?_⟩
  obtain ⟨M1, L2, R1, hM1s, hM1z, hM1f, hl2len, hl20, hl22, hl24, hl28, hl210, hl211, hl213, hl215, hl219,
    hl226, hl29⟩ := miss_sim env st P F p w hpos htab hfp hP hsz hbig hF hF0 hFP
  rw [closureInfos_eq hfp] at hl210 hl211 hl226
  have hfits : (closureInfoOf p).shiftValue.toNat + (closureInfoOf p).numBits.toNat ≤ 16 := by
    unfold closureInfoOf; exact closureInfo_shift_add_numBits _
  have hnbpos : 1 ≤ (closureInfoOf p).numBits.toNat := by
    unfold closureInfoOf; exact closureInfo_numBits_pos _
  have hnb6 : (closureInfoOf p).numBits.toNat ≤ 6 := by
    unfold closureInfoOf
    have hh : ∀ f : Fin 11, (closureInfos.get f).numBits.toNat ≤ 6 := by decide
    exact hh _
  have hus := p.usedSpace.toNat_lt
  have hsv16 : (closureInfoOf p).shiftValue.toNat < 16 := by omega
  have hm1 : ∀ a, (a < 2098808 ∨ 2098812 ≤ a) → (a < F + 40 ∨ F + 46 ≤ a) → M1.get! a = st.mem.get! a :=
    fun a h1 h2 => hM1f a (by simpa [missAddr] using h1) h2
  have hval : ∀ su : Fin 4, (VALUE (p.kings.get su)).toNat ≤ 13 :=
    fun su => (hb.aces_kings_valid su).2.2.2.1
  obtain ⟨M2, L3, R2, hM2s, hM2f, hks, hl3len, hl3k⟩ := ks_loop env M1 P F (closureInfoOf p).shiftValue.toNat
    p.usedSpace.toNat (closureInfoOf p).numBits.toNat
    (fun b => (blockSpace (closureInfoOf p).shiftValue p b).toInt)
    (fun b hb' => by
      rw [hm1 _ (Or.inl (by omega)) (Or.inl (by omega)), hm1 _ (Or.inr (by omega)) (Or.inr (by omega)),
        hm1 _ (Or.inr (by omega)) (Or.inr (by omega)), hm1 _ (Or.inr (by omega)) (Or.inr (by omega)),
        hm1 _ (Or.inr (by omega)) (Or.inr (by omega)),
        space_eq hb st.mem P hpos htab _ b (by omega)])
    hsp
    (fun s hs => by
      rw [hm1 _ (Or.inr (by omega)) (Or.inr (by omega))]
      have := hpos.kings s hs; simp only [u8, readLE_one] at this
      rw [this, ← VALUE_toNat]; exact hval ⟨s, hs⟩)
    hus (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hFP
    ((closureInfoOf p).numBits.toNat - 1) 0 { st with mem := M1 } L2 (by omega) hl2len hl20 hl22 hl24
    hl28 hl210 hl211 hl213 hl219 rfl (fun _ _ => rfl)
    (fun c hc b hb' => by
      show ((M1.get! (F + 40 + c)).toNat.testBit b = true ↔ _)
      rw [hM1z c hc]; simp)
  refine ⟨M2, L3, Runs.append R1 R2, by omega, fun c hc => ?_, fun a h1 h2 => ?_, hl3len, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply byte_eq_of_testBit
    intro b hb8
    rw [hks c hc b hb8, hchar ⟨c, hc⟩ b hb8]
  · rw [hM2f a h2, hM1f a h1 h2]
  all_goals (rw [hl3k _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; assumption)

end Wasm.Func6Prologue
