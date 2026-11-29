import Wasm.Frame
import Seahaven.ConvertPre
import Seahaven.Wasm.SolveSim
import Seahaven.Wasm.SuitSim
import Seahaven.Wasm.CleanupSim
import Seahaven.SolverInvariant

/-!
# Func 8: prologue and suit loop give `convertPre`

The wasm runs `f8pro` and the suit loop; afterwards the position struct holds
`ConvertPre.convertPre g pk`, the closed form of `convertFromPilesKings`'s first
two loops.
-/

namespace Wasm.SolvePre

open Wasm SolverLayout SolverCode8 SuitSim Solver SolverSpec

/-- Wasm freeness of a card is `freeAt` of the converted depths. -/
theorem wfree_iff_freeAt {M : ByteArray} {g : Globals} {F : Nat} {pk : Vector UInt8 11}
    (hc2p : ∀ c (h : c < 64), M.get! (c + 2098624) = g.card2pile[c])
    (hc2d : ∀ c (h : c < 64), M.get! (c + 2098688) = g.card2depth[c])
    (hpd : ∀ i (h : i < 10), M.get! (F + 16 + i) = pk[i]'(by omega))
    (hlt : ∀ (c : Nat) (h : c < 64), (g.card2pile[c]'h).toNat < 10)
    (C : UInt8) (hC : C.toNat < 64) :
    wfree M (F + 16) C.toNat ↔ freeAt g (cvDepths pk) C := by
  unfold wfree freeAt
  have h1 := hlt C.toNat hC
  simp only [dif_pos hC, hc2p _ hC, hc2d _ hC]
  rw [dif_pos (show (g.card2pile.get ⟨C.toNat, hC⟩).toNat < 10 from h1)]
  rw [hpd _ h1]
  simp [cvDepths, Vector.get, Fin.cast]

theorem card_toNat' {s v : Nat} (hs : s < 4) (hv : v < 16) :
    (CARD (UInt8.ofNat s) (UInt8.ofNat v)).toNat = s * 16 + v := cv_card_toNat hs hv

theorem sumFrom_eq (g : Globals) (d : Vector UInt8 10) :
    sumFrom (fun s => cvAceVal g d s) 0 = cvAcePrefix g d 4 := by
  simp [sumFrom, cvAcePrefix, List.finRange, List.range', List.ofFn, Fin.foldr, Fin.foldr.loop]
  omega

theorem depthPrefix_eq (pk : Vector UInt8 11) :
    cvDepthPrefix pk 10 = ∑ i : Fin 10, (pk[i.val]'(by omega)).toNat := by
  simp [cvDepthPrefix, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, Fin.sum_univ_succ,
    cvDepths_get]
  omega

theorem cvHash_toNat (pk : Vector UInt8 11) :
    (cvHash pk).toNat = (∑ i : Fin 10, (pk[i.val]'(by omega)).toNat * 6 ^ (i : Nat)) % 2 ^ 32 := by
  simp [cvHash, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, Fin.sum_univ_succ,
    pileHashes, UInt32.toNat_add, UInt32.toNat_mul, Vector.get, cvDepths, Fin.cast]
  omega

set_option maxHeartbeats 1000000 in
/-- The wasm prologue and suit loop. -/
theorem pre_sim {σ} (env : Env σ) (st : Store σ) (g : Globals) (pk : Vector UInt8 11) (SP e len : Nat)
    (hg : GlobalsAt st.mem g) (hwf : WellFormedLayout g)
    (hSP : 2099400 + 48 ≤ SP) (hSP2 : SP ≤ 2164848) (he : SP ≤ e) (he2 : e + 11 ≤ st.mem.size)
    (hsz : st.mem.size < 2 ^ 32) (hlen : len < 2 ^ 32)
    (hpk : ∀ i (h : i < 11), st.mem.get! (e + i) = pk[i]) (hval : ValidDepths pk)
    (hcount : CvCountBound g pk) :
    ∃ (M : ByteArray) (ls : List Val),
      Runs env (f8pro ++ [.loop .empty f8suit])
        ⟨{ st with globals := #[.i32 (BitVec.ofNat 32 SP)] },
         [.i32 (BitVec.ofNat 32 e), .i32 (BitVec.ofNat 32 len)] ++ List.replicate 24 (Val.i32 0), []⟩
        (.normal, ⟨{ st with mem := M, globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] }, ls, []⟩) ∧
      PosAt M (SP - 48 + 12) (convertPre g pk) ∧ M.size = st.mem.size ∧
      ls.length = 26 ∧ ls[0]? = some (.i32 (BitVec.ofNat 32 e)) ∧
      ls[2]? = some (.i32 (BitVec.ofNat 32 (SP - 48))) ∧
      ls[4]? = some (.i32 (BitVec.ofNat 32 (SP - 48 + 16))) ∧
      ls[13]? = some (.i32 (BitVec.ofNat 32 (SP - 48 + 36))) ∧
      ls[15]? = some (.i32 (BitVec.ofNat 32 (SP - 48 + 40))) ∧
      (∀ a, a < SP - 48 ∨ SP ≤ a → a < 2098804 ∨ 2098812 ≤ a → M.get! a = st.mem.get! a) ∧
      (∀ k (hk : k < 11), M.get! (SP - 48 + k) = pk[k]) := by
  have hd : ∀ i, i < 10 → (st.mem.get! (e + i)).toNat ≤ 5 := fun i hi => by
    rw [hpk i (by omega)]; exact hval ⟨i, hi⟩
  obtain ⟨M1, ls1, hrun1, hl1len, hl1_2, hl1_4, hl1_5, hl1_7, hl1_13, hl1_15, hM1s, hM1f, hhit, hmiss,
    hres, hpd, hpf, hus, hfp, hba, hhash⟩ := SolveSim.prologue_runs env st SP e len hSP hSP2 he he2 hsz hlen hd
  -- the globals, read in the prologue's memory
  have hc2p : ∀ c (h : c < 64), M1.get! (c + 2098624) = g.card2pile[c] := fun c h => by
    rw [hM1f _ (by omega) (by omega)]
    have := hg.card2pile c h; simp only [u8, readLE_one, card2pileAddr] at this
    exact UInt8.toNat_inj.1 (by rw [show c + 2098624 = 2098624 + c by omega]; exact this)
  have hc2d : ∀ c (h : c < 64), M1.get! (c + 2098688) = g.card2depth[c] := fun c h => by
    rw [hM1f _ (by omega) (by omega)]
    have := hg.card2depth c h; simp only [u8, readLE_one, card2depthAddr] at this
    exact UInt8.toNat_inj.1 (by rw [show c + 2098688 = 2098688 + c by omega]; exact this)
  have hpd' : ∀ i (h : i < 10), M1.get! (SP - 48 + 16 + i) = pk[i]'(by omega) := fun i h => by
    rw [hpd i h, hpk i (by omega)]
  have hW : ∀ s v, s < 4 → v ≤ 14 →
      (wfree M1 (SP - 48 + 16) (s * 16 + v) ↔ freeAt g (cvDepths pk) (CARD (UInt8.ofNat s) (UInt8.ofNat v))) :=
    fun s v hs hv => by
      have := wfree_iff_freeAt (F := SP - 48) hc2p hc2d hpd' hwf.card2pile_lt
        (CARD (UInt8.ofNat s) (UInt8.ofNat v)) (by rw [card_toNat' hs (by omega)]; omega)
      rwa [card_toNat' hs (by omega)] at this
  have hA13 : ∀ s, cvAceVal g (cvDepths pk) s ≤ 13 := fun s => cvAceVal_le_13 g (cvDepths pk) s
  have hfree : ∀ s v, s < 4 → 1 ≤ v → v ≤ cvAceVal g (cvDepths pk) s → wfree M1 (SP - 48 + 16) (s * 16 + v) :=
    fun s v hs h1 h2 => by
      rw [hW s v hs (by have := hA13 s; omega)]
      have := runLen_holds (aceFree g (cvDepths pk) s) 13 (v - 1) (by unfold cvAceVal at h2; omega)
      unfold aceFree at this
      rwa [show v - 1 + 1 = v by omega] at this
  have hstop : ∀ s, s < 4 → cvAceVal g (cvDepths pk) s < 13 →
      ¬ wfree M1 (SP - 48 + 16) (s * 16 + (cvAceVal g (cvDepths pk) s + 1)) := fun s hs ha => by
    rw [hW s _ hs (by omega)]
    exact runLen_stop (aceFree g (cvDepths pk) s) 13 ha
  have hkr : ∀ s, s < 4 → cvAceVal g (cvDepths pk) s < 13 → cvKingRun g (cvDepths pk) s ≤ 12 - cvAceVal g (cvDepths pk) s :=
    fun s hs ha => by
      refine Nat.le_of_not_lt fun hlt => ?_
      have := runLen_holds (kingFree g (cvDepths pk) s) 13 (12 - cvAceVal g (cvDepths pk) s) (by unfold cvKingRun at hlt; omega)
      unfold kingFree at this
      rw [show 13 - (12 - cvAceVal g (cvDepths pk) s) = cvAceVal g (cvDepths pk) s + 1 by omega] at this
      exact runLen_stop (aceFree g (cvDepths pk) s) 13 ha this
  have hkfree : ∀ s, s < 4 → cvAceVal g (cvDepths pk) s < 13 → ∀ t, t < cvKingRun g (cvDepths pk) s →
      wfree M1 (SP - 48 + 16) (s * 16 + (13 - t)) := fun s hs ha t ht => by
    rw [hW s _ hs (by omega)]
    exact runLen_holds (kingFree g (cvDepths pk) s) 13 t ht
  have hkstop : ∀ s, s < 4 → cvAceVal g (cvDepths pk) s < 13 →
      ¬ wfree M1 (SP - 48 + 16) (s * 16 + (13 - cvKingRun g (cvDepths pk) s)) := fun s hs ha => by
    rw [hW s _ hs (by omega)]
    exact runLen_stop (kingFree g (cvDepths pk) s) 13 (by have := hkr s hs ha; unfold cvKingRun at this; omega)
  have hcp : ∀ s v, s < 4 → 1 ≤ v → v ≤ 13 → (M1.get! (s * 16 + v + 2098624)).toNat < 16 :=
    fun s v hs h1 h2 => by rw [hc2p _ (by omega)]; have := hwf.card2pile_lt (s * 16 + v) (by omega); omega
  -- the bytes sum to the depth prefix
  have hsumd : ∑ i : Fin 10, (st.mem.get! (e + i)).toNat = cvDepthPrefix pk 10 := by
    rw [depthPrefix_eq]; exact Finset.sum_congr rfl (fun i _ => by rw [hpk i (by omega)])
  have hcnt := hcount
  unfold CvCountBound at hcnt
  obtain ⟨Mf, lsF, hfs, hfo, hfe, hfc, hfu, hloop⟩ := suit_loop env
    { st with globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] } M1 (SP - 48)
    (fun s => cvAceVal g (cvDepths pk) s) (fun s => cvKingRun g (cvDepths pk) s) (by omega) hsz
    (fun s _ => hA13 s) hcp hfree hstop hkr hkfree hkstop 3 0 M1 ls1 rfl hM1s (by omega)
    (fun _ _ => rfl) (by rw [hus, hsumd, sumFrom_eq]; omega)
    hl1_2 hl1_4 hl1_5 hl1_7 hl1_13 hl1_15 (by omega)
  have lf := fun x hx => RunsI.locals_frame env hloop x hx
  have l0 := (Runs.locals_frame env hrun1 0 (by decide)).1
  simp only at l0 lf
  refine ⟨Mf, lsF, Runs.append hrun1 (Runs.cons hloop (Runs.nil _)), ?_, by rw [hfs, hM1s],
    by rw [(lf 0 (by decide)).2, hl1len], by rw [(lf 0 (by decide)).1, l0]; rfl,
    by rw [(lf 2 (by decide)).1, hl1_2], by rw [(lf 4 (by decide)).1, hl1_4],
    by rw [(lf 13 (by decide)).1, hl1_13], by rw [(lf 15 (by decide)).1, hl1_15],
    fun a h1 h2 => by rw [hfo a (by omega), hM1f a h1 h2],
    fun k hk => by rw [hfo _ (Or.inl (by omega)), hres k hk, hpk k hk]⟩
  have hlow : ∀ x, x < SP - 48 + 36 → Mf.get! x = M1.get! x := fun x hx => hfo x (Or.inl hx)
  apply CleanupSim.PosAt.of_get
  · rw [readLE_congr (fun j hj => hlow _ (by omega)), hhash]
    simp only [convertPre, cvHash_toNat]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [hpk i (by omega)])
  · intro i hi
    rw [hlow _ (by omega), show SP - 48 + 12 + 4 + i = SP - 48 + 16 + i by omega, hpd' i hi]
    simp [convertPre, cvDepths, Vector.getElem_ofFn]
  · intro i hi
    rw [hlow _ (by omega), show SP - 48 + 12 + 14 + i = SP - 48 + 26 + i by omega, hpf i hi]
    simp [convertPre]
  · intro i hi
    rw [show SP - 48 + 12 + 24 + i = i + (SP - 48 + 36) by omega, (hfc i (by omega) hi).1]
    simp only [convertPre, Vector.getElem_ofFn]
    apply UInt8.toNat_inj.1
    rw [card_toNat' hi (by have := hA13 i; omega), UInt8.toNat_ofNat']
    have := hA13 i; omega
  · intro i hi
    rw [show SP - 48 + 12 + 28 + i = i + (SP - 48 + 40) by omega, (hfc i (by omega) hi).2]
    simp only [convertPre, Vector.getElem_ofFn, kcOf, cvKingVal]
    apply UInt8.toNat_inj.1
    split
    · rw [card_toNat' hi (by omega), UInt8.toNat_ofNat']; omega
    · rw [card_toNat' hi (by omega), UInt8.toNat_ofNat']; omega
  · apply UInt8.toNat_inj.1
    rw [show SP - 48 + 12 + 32 = SP - 48 + 44 by omega, hfu, hus, hsumd, sumFrom_eq]
    simp only [convertPre, UInt8.toNat_ofNat']
    omega
  · rw [show SP - 48 + 12 + 33 = SP - 48 + 45 by omega, hfo _ (Or.inr (le_refl _)), hfp]; rfl
  · rw [show SP - 48 + 12 + 34 = SP - 48 + 46 by omega, hfo _ (Or.inr (by omega)), hba]; rfl

end Wasm.SolvePre
