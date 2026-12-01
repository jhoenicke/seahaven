import Seahaven.Webassembly.Relations
import Seahaven.SolverRealSpec

/-!
# `cleanupPile`'s loop guards as facts about the memory

Lean's merge and freed loops (`SolverRealSpec.cleanupPile_nonempty_eq`) stop after `m` resp.
`f` steps; `merge_guards` and `freed_guards` restate their guards as byte reads of the wasm
memory.  Independent of the code; taken over from the proof of the emscripten build.
-/

namespace Seahaven.Webassembly.CleanupGuards

open Wasm Solver Layout

/-- The new `busyAces` byte as the wasm computes it. -/
def busyVal (x : UInt8) (s : Nat) : UInt8 :=
  UInt8.ofNat (BitVec.ofNat 32 x.toNat ||| 1#32 <<< s).toNat

set_option maxRecDepth 100000 in
theorem busyVal_all : ∀ n, n < 256 → ∀ s, s < 4 →
    busyVal (UInt8.ofNat n) s = UInt8.ofNat n ||| (1 : UInt8) <<< UInt8.ofNat s := by
  decide

theorem u8_sub_ofNat (x : UInt8) {i : Nat} (h : i ≤ x.toNat) :
    (x - UInt8.ofNat i).toNat = x.toNat - i := by
  have := x.toNat_lt
  simp only [UInt8.toNat_sub, UInt8.toNat_ofNat']
  omega

theorem u8_add_ofNat (x : UInt8) {i : Nat} (h : x.toNat + i < 256) :
    (x + UInt8.ofNat i).toNat = x.toNat + i := by
  simp only [UInt8.toNat_add, UInt8.toNat_ofNat']
  omega

theorem u8_add_ofNat_one (x : UInt8) {i : Nat} (h : x.toNat + i + 1 < 256) :
    (x + UInt8.ofNat i + 1).toNat = x.toNat + i + 1 := by
  simp only [UInt8.toNat_add, UInt8.toNat_ofNat']
  have : (1 : UInt8).toNat = 1 := rfl
  omega

open Solver in
/-- Lean's merge-loop guards, as facts about the wasm memory. -/
theorem merge_guards {M : ByteArray} {g : Globals} (hg : LayoutAt M g) {pile : Nat}
    (hpile : pile < 10) (pu : UInt32) (hp : pu.toNat = pile) (ph : UInt32) (p : PosType) {d B : UInt8} (hd1 : 1 ≤ d.toNat)
    (hd5 : d.toNat ≤ 5) (hb : B.toNat < 64) (m : Nat)
    (hmg : ∀ i, i < m → mergeGuard g pu (mergeIter ph i ⟨p, d, 1, B⟩))
    (hmx : ¬ mergeGuard g pu (mergeIter ph m ⟨p, d, 1, B⟩)) :
    m < d.toNat ∧
      (∀ i, i < m → (M.get! (d.toNat - i + (pile * 5 + 2098752) - 2)).toNat = B.toNat + i + 1) ∧
      (1 < d.toNat - m →
        (M.get! (d.toNat - m + (pile * 5 + 2098752) - 2)).toNat ≠ B.toNat + m + 1) := by
  simp only [mergeIter_eq, mergeGuard] at hmg hmx
  -- the depth guard: `1 < d - i`
  have hdep : ∀ i, i ≤ d.toNat → (1 < d - UInt8.ofNat i ↔ 1 < d.toNat - i) := fun i hi => by
    rw [UInt8.lt_iff_toNat_lt, u8_sub_ofNat d hi]; rfl
  have hm : m < d.toNat := by
    refine Nat.lt_of_not_le fun hle => ?_
    have := (hmg (d.toNat - 1) (by omega)).1
    rw [hdep _ (by omega)] at this
    omega
  -- the card read, at index `d - i - 2`
  have hread : ∀ i, i < d.toNat → 1 < d.toNat - i →
      (M.get! (d.toNat - i + (pile * 5 + 2098752) - 2)).toNat =
        ((g.pos2card[pile]'hpile)[d.toNat - i - 2]'(by omega)).toNat := fun i hi h1 => by
    have := hg.pos2card pile (d.toNat - i - 2) hpile (by omega)
    simp only [u8, readLE_one, pos2cardAddr] at this
    rw [← this]; congr 2; omega
  have hidx : ∀ i, i < d.toNat → 1 < d.toNat - i →
      ((d - UInt8.ofNat i) - 2).toUInt32.toNat = d.toNat - i - 2 := fun i hi h1 => by
    show ((d - UInt8.ofNat i) - 2).toNat = _
    have h2 : (2 : UInt8).toNat = 2 := rfl
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, u8_sub_ofNat d (by omega), h2]; omega),
      u8_sub_ofNat d (by omega), h2]
  refine ⟨hm, fun i hi => ?_, fun h1 => ?_⟩
  · obtain ⟨h1, h2⟩ := hmg i hi
    rw [hdep _ (by omega)] at h1
    have := h2 (by rw [hp]; exact hpile) (by rw [hidx i (by omega) h1]; omega)
    rw [hread i (by omega) h1]
    simp only [hp, hidx i (by omega) h1] at this
    rw [this, u8_add_ofNat_one _ (by omega)]
  · intro heq
    apply hmx
    refine ⟨(hdep _ (by omega)).2 h1, fun h10 h5 => ?_⟩
    apply UInt8.toNat_inj.1
    have e := hread m hm h1
    rw [heq] at e
    simp only [hp, hidx m hm h1]
    rw [← e, u8_add_ofNat_one _ (by omega)]

open Solver in
/-- Lean's freed-loop guards, as facts about the wasm memory. -/
theorem freed_guards {M : ByteArray} {g : Globals} {P : Nat} {game : PosType}
    (hg : LayoutAt M g) (hpos : PosAt M P game)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    {B : UInt8} (hb1 : 1 ≤ B.toNat) (hb : B.toNat < 64) (r0 : PosType) (fl : UInt8)
    (hr0a : r0.aces = game.aces) (hr0d : r0.pileDepth = game.pileDepth) (f : Nat)
    (hfg : ∀ i, i < f → freedGuard g (SUIT B) (freedIter i ⟨r0, fl, B - 1⟩))
    (hfx : ¬ freedGuard g (SUIT B) (freedIter f ⟨r0, fl, B - 1⟩)) :
    f ≤ B.toNat - 1 ∧
      (∀ j, j < f → (M.get! (P + B.toNat / 16 + 24)).toNat < B.toNat - 1 - j ∧
        (M.get! (P + 4 + (M.get! (B.toNat - 1 - j + 2098624)).toNat)).toNat ≤
          (M.get! (B.toNat - 1 - j + 2098688)).toNat) ∧
      ¬ ((M.get! (P + B.toNat / 16 + 24)).toNat < B.toNat - 1 - f ∧
        (M.get! (P + 4 + (M.get! (B.toNat - 1 - f + 2098624)).toNat)).toNat ≤
          (M.get! (B.toNat - 1 - f + 2098688)).toNat) := by
  have hs : (SUIT B).toUInt32.toNat = B.toNat / 16 := SUIT_toNat B
  have hs4 : B.toNat / 16 < 4 := by omega
  simp only [freedIter_eq, freedGuard, hr0a, hr0d] at hfg hfx
  -- the reads, in Lean terms
  have haces : (M.get! (P + B.toNat / 16 + 24)).toNat = (game.aces[B.toNat / 16]'hs4).toNat := by
    have := hpos.aces (B.toNat / 16) hs4
    simp only [u8, readLE_one] at this
    rw [← this]; congr 2; omega
  have hcp : ∀ x (hx : x < 64), (M.get! (x + 2098624)).toNat = (g.card2pile[x]'hx).toNat :=
    fun x hx => by
      have := hg.card2pile x hx
      simp only [u8, readLE_one, card2pileAddr] at this
      rw [← this]; congr 2; omega
  have hcd : ∀ x (hx : x < 64), (M.get! (x + 2098688)).toNat = (g.card2depth[x]'hx).toNat :=
    fun x hx => by
      have := hg.card2depth x hx
      simp only [u8, readLE_one, card2depthAddr] at this
      rw [← this]; congr 2; omega
  have hpd : ∀ i (hi : i < 10), (M.get! (P + 4 + i)).toNat = (game.pileDepth[i]'hi).toNat :=
    fun i hi => by
      have := hpos.pileDepth i hi
      simp only [u8, readLE_one] at this
      exact this
  have hprev : ∀ j, j ≤ B.toNat - 1 → (B - 1 - UInt8.ofNat j).toNat = B.toNat - 1 - j := fun j hj => by
    have h1 : (B - 1).toNat = B.toNat - 1 := by
      have := u8_sub_ofNat B (i := 1) hb1; simpa using this
    rw [u8_sub_ofNat _ (by omega), h1]
  -- Lean's guard at `j`, in wasm terms
  have hguard : ∀ j, j ≤ B.toNat - 1 →
      (((∀ (h4 : (SUIT B).toUInt32.toNat < 4),
          game.aces[(SUIT B).toUInt32.toNat]'h4 < B - 1 - UInt8.ofNat j) ∧
        ∀ (h64 : (B - 1 - UInt8.ofNat j).toUInt32.toNat < 64)
          (h10 : (g.card2pile[(B - 1 - UInt8.ofNat j).toUInt32.toNat]'h64).toUInt32.toNat < 10),
          (g.card2depth[(B - 1 - UInt8.ofNat j).toUInt32.toNat]'h64).toNat ≥
            (game.pileDepth[(g.card2pile[(B - 1 - UInt8.ofNat j).toUInt32.toNat]'h64).toUInt32.toNat]'h10).toNat) ↔
       ((M.get! (P + B.toNat / 16 + 24)).toNat < B.toNat - 1 - j ∧
        (M.get! (P + 4 + (M.get! (B.toNat - 1 - j + 2098624)).toNat)).toNat ≤
          (M.get! (B.toNat - 1 - j + 2098688)).toNat)) := fun j hj => by
    have hpj : (B - 1 - UInt8.ofNat j).toUInt32.toNat = B.toNat - 1 - j := hprev j hj
    have hcpj := hpiles (B.toNat - 1 - j) (by omega)
    simp only [hs, hpj, UInt8.lt_iff_toNat_lt, ge_iff_le, hprev j hj]
    rw [haces, hcp _ (by omega), hcd _ (by omega), hpd _ hcpj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1 hs4, h2 (by omega) hcpj⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun _ => h1, fun _ _ => h2⟩
  have hf : f ≤ B.toNat - 1 := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have := (hguard (B.toNat - 1) (Nat.le_refl _)).1 (hfg _ hlt)
    omega
  exact ⟨hf, fun j hj => (hguard j (by omega)).1 (hfg j hj),
    fun h => hfx ((hguard f hf).2 h)⟩

end Seahaven.Webassembly.CleanupGuards
