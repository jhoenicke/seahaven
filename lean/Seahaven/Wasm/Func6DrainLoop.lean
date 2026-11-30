import Seahaven.Wasm.Func6DrainWalk
import Seahaven.Wasm.Func6DrainSpec

/-!
# Func 6 drain: one `moveAces`, the `busyAces` loop, and `DrainSim6`

Func 8's `drain_iter` / `drain_loop` / `drain_sim` (`DrainLoop`) for func 6's copy.  At the
start of a `moveAces` the suit locals (30, 31) are not yet set, so the iteration is stated with
`DLI6`, which has them as parameters.  `drain_sim6` proves `Func6DrainSpec.DrainSim6`.
-/

namespace Wasm.Func6Drain

open Wasm SolverLayout Func6DrainCode CleanupSim DrainMerge DrainStep DrainWalk DrainLoop Solver
  SolverSpec

set_option linter.unusedSimpArgs false

/-- Func 6's drain locals with the suit locals 30, 31 free (start of a `moveAces`). -/
def DLI6 (X : Nat → Val) (F : Nat)
    (m1 m3 m4 m5 m6 m7 m8 m10 m11 m13 m14 m18 m21 m22 m23 m24 m25 m30 m31 : Val) : List Val :=
  [X 0, m1, .i32 (BitVec.ofNat 32 (F + 12)), m3, m4, m5, m6, m7, m8, X 9, m10, m11, X 12, m13, m14,
   X 15, X 16, .i32 (BitVec.ofNat 32 (F + 16)), m18, X 19, .i32 (BitVec.ofNat 32 (F + 26)), m21, m22,
   m23, m24, m25, X 26, X 27, .i32 (BitVec.ofNat 32 (F + 40)), .i32 (BitVec.ofNat 32 (F + 36)),
   m30, m31, X 32, X 33, X 34]

/-! ## One `moveAces` -/

theorem drain_iter6 {σ} (env : Env σ) (st : Store σ) (g : Globals) (F : Nat) (H0 : UInt32)
    (X : Nat → Val) (hF : 2098800 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64)
    (hcd5 : ∀ i (h : i < 64), 1 ≤ i % 16 → i % 16 ≤ 13 → (g.card2depth[i]'h).toNat ≤ 5)
    (game game1 : PosType) (fk acc : UInt16) (M : ByteArray) (w : BitVec 32)
    (y3 y4 y5 y6 y8 y10 y11 y13 y14 y18 y22 y23 y24 y25 y30 y31 : Val)
    (hb0 : game.busyAces ≠ 0) (hb16 : game.busyAces.toNat < 16)
    (haces : ∀ i (h : i < 4), (game.aces[i]'h).toNat < 64 ∧ (game.aces[i]'h).toNat % 16 ≤ 13)
    (hw : w.toNat % 256 = game.busyAces.toNat)
    (hMs : M.size = st.mem.size) (hMF : F + 48 ≤ M.size) (hlay : LayoutAt M g) (htab : TablesAt M)
    (hpos : PosAt M (F + 12) { game with hash := H0 })
    (hm : moveAces (g, game) = .ok fk (g, game1)) :
    ∃ (M' : ByteArray) (w' : BitVec 32)
      (z3 z4 z5 z6 z8 z10 z11 z13 z14 z18 z22 z23 z24 z25 z30 z31 : Val),
      M'.size = M.size ∧ (∀ a, a < F + 16 ∨ F + 48 ≤ a → M'.get! a = M.get! a) ∧
      PosAt M' (F + 12) { game1 with hash := H0 } ∧ w'.toNat % 256 = game1.busyAces.toNat ∧
      Runs env drainIter6
        ⟨{ st with mem := M }, DLI6 X F (.i32 w) y3 y4 y5 y6 (.i32 game.hash.toBitVec) y8 y10 y11 y13
          y14 y18 (.i32 (BitVec.ofNat 32 acc.toNat)) y22 y23 y24 y25 y30 y31, []⟩
        (if game1.busyAces = 0 then .normal else .br 0,
         ⟨{ st with mem := M' }, DLI6 X F (.i32 w') z3 z4 z5 z6 (.i32 game1.hash.toBitVec) z8 z10 z11
          z13 z14 z18 (.i32 (BitVec.ofNat 32 (acc &&& fk).toNat)) z22 z23 z24 z25 z30 z31, []⟩) := by
  -- the Lean side: `moveAces` = walk + postlude
  have h4 : ctz game.busyAces < 4 :=
    ctz_lt_four (by rw [UInt8.lt_iff_toNat_lt]; exact hb16) hb0
  generalize hsuit : ctz game.busyAces = s at h4 hm
  have hs4 : (UInt32.ofNat s).toNat < 4 := by rw [UInt32.toNat_ofNat']; omega
  have hsN : (UInt32.ofNat s).toNat = s := by rw [UInt32.toNat_ofNat']; omega
  rw [moveAces_eq_explicit] at hm
  unfold moveAcesExplicit at hm
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, Vector.getE,
    getElem?_pos, hs4, pure, EStateM.pure, hsuit] at hm
  simp only [hsN] at hm
  obtain ⟨hA64, hA13⟩ := haces s h4
  generalize hA : game.aces[s]'h4 = A at hm hA64 hA13
  have hA1 : A + 1 = UInt8.ofNat (A.toNat + 1) := by
    apply UInt8.toNat_inj.1; rw [UInt8.toNat_add, UInt8.toNat_ofNat']; simp
  rw [hA1] at hm
  generalize hW : Lean.Loop.forIn Lean.Loop.mk _ (moveAcesBody _) _ = W at hm
  rcases W with ⟨r, st'⟩ | ⟨e, st'⟩
  swap
  · simp at hm
  have hAF : M.get! (F + 36 + s) = A := by
    have := PosAt.get_aces hpos h4
    rwa [show F + 12 + 24 + s = F + 36 + s by omega, hA] at this
  have hctz : Num.ctz w = s := by rw [← hsuit]; exact ctz_wasm w game.busyAces hb0 hb16 hw
  have hand := land14_le (A.toNat + 1)
  -- the walk prefix: suit, ace, the first card's check
  have hpre : ∀ R, Runs env [.if_ .empty [.local_get 4, .local_set 3, .br 1] [],
        .loop .empty [.block .empty walkBody6], .local_get 21, .local_get 22, .binop .i32 .and,
        .local_set 21]
      ⟨{ st with mem := M }, DL6 X F s (.i32 (BitVec.ofNat 32 (A.toNat + 1))) y3
        (.i32 (BitVec.ofNat 32 A.toNat)) y5 (.i32 (BitVec.ofNat 32 0)) (.i32 game.hash.toBitVec) y8 y10 y11
        y13 y14 y18 (.i32 (BitVec.ofNat 32 acc.toNat)) (.i32 (BitVec.ofNat 32 65535)) y23 y24 y25,
        [.i32 (if decide ((A.toNat + 1) &&& 14 = 14) = true then 1 else 0)]⟩ R →
      Runs env walkBlk6
      ⟨{ st with mem := M }, DLI6 X F (.i32 w) y3 y4 y5 (.i32 (BitVec.ofNat 32 0))
        (.i32 game.hash.toBitVec) y8 y10 y11 y13 y14 y18 (.i32 (BitVec.ofNat 32 acc.toNat))
        (.i32 (BitVec.ofNat 32 65535)) y23 y24 y25 y30 y31, []⟩ R := by
    intro R hR
    simp only [walkBlk6, walkPre6, walkEnd6, DL6, DLI6, List.cons_append, List.nil_append,
      List.append_assoc] at hR ⊢
    iterate 3 wstep
    rw [show Num.unop IUnOp.ctz w = BitVec.ofNat 32 s by simp only [Num.unop, hctz]]
    iterate 5 wstep
    rw [hAF]
    iterate 7 wstep
    exact hR
  have hfkF : acc &&& (65535 : UInt16) = acc := by rw [UInt16.and_comm]; exact MidSim.ffff_and acc
  -- the walk, entered or not: a common state before the postlude
  have hWB : ∃ (G2 : PosType) (f2 : UInt8) (cE : Nat) (fk2 : UInt16) (M2 : ByteArray)
      (z1 z4 z5 z8 z10 z11 z13 z14 z18 z22 z23 z24 z25 : Val),
      r = (fk2, g, G2, UInt8.ofNat cE, f2) ∧ st' = (g, G2) ∧ 1 ≤ cE ∧ cE ≤ 64 ∧
      M2.size = M.size ∧ (∀ a, a < F + 16 ∨ F + 48 ≤ a → M2.get! a = M.get! a) ∧
      PosAt M2 (F + 12) { G2 with hash := H0 } ∧
      ∀ R, Runs env drainPost6 ⟨{ st with mem := M2 }, DL6 X F s z1 (.i32 (BitVec.ofNat 32 (cE - 1)))
          z4 z5 (.i32 (BitVec.ofNat 32 f2.toNat)) (.i32 G2.hash.toBitVec) z8 z10 z11 z13 z14 z18
          (.i32 (BitVec.ofNat 32 (acc &&& fk2).toNat)) z22 z23 z24 z25, []⟩ R →
        Runs env drainIter6
        ⟨{ st with mem := M }, DLI6 X F (.i32 w) y3 y4 y5 y6 (.i32 game.hash.toBitVec) y8 y10 y11 y13
          y14 y18 (.i32 (BitVec.ofNat 32 acc.toNat)) y22 y23 y24 y25 y30 y31, []⟩ R := by
    by_cases hskip : 13 < (A.toNat + 1) % 16
    · -- the suit is already complete: no walk
      have hvl : ¬ VALUE (UInt8.ofNat (A.toNat + 1)) ≤ 13 := by
        rw [UInt8.le_iff_toNat_le, VALUE_toNat, UInt8.toNat_ofNat']; simp; omega
      rw [Lean.Loop.forIn_eq_of_monadTail] at hW
      simp only [moveAcesBody, hvl, bind, EStateM.bind, pure, EStateM.pure, reduceIte] at hW
      injection hW with hr hst
      subst hr hst
      refine ⟨game, 0, A.toNat + 1, 65535, M, .i32 (BitVec.ofNat 32 (A.toNat + 1)),
        .i32 (BitVec.ofNat 32 A.toNat), y5, y8, y10, y11, y13, y14, y18, .i32 (BitVec.ofNat 32 65535),
        y23, y24, y25, rfl, rfl, by omega, by omega, rfl, fun _ _ => rfl, hpos, fun R hR => ?_⟩
      rw [hfkF, Nat.add_sub_cancel] at hR
      simp only [drainIter6, drainPre6, DLI6, List.cons_append, List.nil_append]
      iterate 4 wstep
      apply Runs.block_head (np := 0) (nr := 0) (by rfl)
      · apply hpre
        have heq : (A.toNat + 1) &&& 14 = 14 := by rw [land14_iff]; omega
        simp only [heq, decide_true, if_true]
        apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl (by decide)
        · simp only [DL6]
          iterate 2 wstep
          exact Runs.br_head _
        · rfl
      · simp only [afterBlock]
        simp only [DL6] at hR
        exact hR
    · -- the walk
      have hv1 : 1 ≤ (A.toNat + 1) % 16 := by omega
      obtain ⟨cE, M2, z1, z4, z5, z8, z10, z11, z13, z14, z18, z23, z24, z25, hr1, hst, hcE, hcE1, hcE64,
        hM2s, hM2f, hpos2, hrunW⟩ := walk_loop6 env st g F (UInt32.ofNat s) H0 X
        (.i32 (BitVec.ofNat 32 acc.toNat)) hs4 hF hsz hpiles hreal hcd5 _ (A.toNat + 1) 0 65535 game M
        y3 y5 y8 y10 y11 y13 y14 y18 y23 y24 y25 r st' rfl hv1 (by omega) (by omega) (by simp; omega)
        hMs hMF hlay htab hpos hW
      rw [hsN, Nat.add_sub_cancel] at hrunW
      obtain ⟨r1, r2, r3, r4, r5⟩ := r
      simp only at hr1 hst hcE hpos2 hrunW
      subst hr1 hcE hst
      refine ⟨r3, r5, cE, r1, M2, z1, z4, z5, z8, z10, z11, z13, z14, z18,
        .i32 (BitVec.ofNat 32 r1.toNat), z23, z24, z25, rfl, rfl, hcE1, hcE64, hM2s, hM2f, hpos2,
        fun R hR => ?_⟩
      simp only [drainIter6, drainPre6, DLI6, List.cons_append, List.nil_append]
      iterate 4 wstep
      apply Runs.block_head (np := 0) (nr := 0) (by rfl)
      · apply hpre
        have hne : (A.toNat + 1) &&& 14 ≠ 14 := by rw [Ne, land14_iff]; omega
        simp only [hne, decide_false, Bool.false_eq_true, if_false]
        apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
        simp only [afterBlock]
        refine Runs.cons hrunW ?_
        simp only [DL6]
        iterate 4 wstep
        rw [MidSim.and16]
        exact Runs.nil _
      · simp only [afterBlock]
        simp only [DL6] at hR
        exact hR
  obtain ⟨G2, f2, cE, fk2, M2, z1, z4, z5, z8, z10, z11, z13, z14, z18, z22, z23, z24, z25, hr, hst,
    hcE1, hcE64, hM2s, hM2f, hpos2, hpost⟩ := hWB
  subst hr hst
  have hc1 : UInt8.ofNat cE - 1 = UInt8.ofNat (cE - 1) := by
    apply UInt8.toNat_inj.1
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat']; simp; omega),
      UInt8.toNat_ofNat', UInt8.toNat_ofNat']; simp; omega
  simp only [hc1, Vector.setE, hs4, dif_pos, EStateM.bind, EStateM.pure, set, EStateM.set, bind, pure] at hm
  simp only [hsN] at hm
  have hb2 : M2.get! (F + 46) = G2.busyAces := by
    have := PosAt.get_busyAces hpos2; rwa [show F + 12 + 34 = F + 46 by omega] at this
  have hu2 : M2.get! (F + 44) = G2.usedSpace := by
    have := PosAt.get_usedSpace hpos2; rwa [show F + 12 + 32 = F + 44 by omega] at this
  obtain ⟨hd1, hd2, hd3⟩ := busy_dec G2.busyAces s h4
  have hf2 : UInt8.ofNat f2.toNat = f2 := UInt8.ofNat_toNat
  generalize hw' : BitVec.ofNat 32 G2.busyAces.toNat + 4294967295#32 <<< s = w' at hd2 hd3
  have p1 := PosAt.set_usedSpace hpos2 (G2.usedSpace - f2) (by omega)
  rw [show F + 12 + 32 = F + 44 by omega] at p1
  have p2 := PosAt.set_aces p1 h4 (UInt8.ofNat (cE - 1)) (by simp; omega)
  rw [show F + 12 + 24 + s = F + 36 + s by omega] at p2
  -- the final `br_if`, on the new `busyAces`
  have hbr : ∀ (M3 : ByteArray) (ls : List Val) (b1 : UInt8), b1 = G2.busyAces - 1 <<< UInt8.ofNat s →
      Runs env [.br_if 0] ⟨{ st with mem := M3 }, ls, [.i32 (w' &&& 255#32)]⟩
        (if b1 = 0 then .normal else .br 0, ⟨{ st with mem := M3 }, ls, []⟩) := by
    intro M3 ls b1 hb1
    subst hb1
    by_cases hz : G2.busyAces - 1 <<< UInt8.ofNat s = 0
    · rw [if_pos hz]
      have h0 : w' &&& 255#32 = 0#32 := by
        apply BitVec.eq_of_toNat_eq; rw [hd3, hd2, hz]; rfl
      exact Runs.br_if_not (s := []) (by rw [h0]; rfl) (Runs.nil _)
    · rw [if_neg hz]
      have h0 : w' &&& 255#32 ≠ 0#32 := by
        intro h; apply hz; apply UInt8.toNat_inj.1
        have := congrArg BitVec.toNat h; rw [hd3, hd2] at this; simpa using this
      exact Runs.br_if_taken (v := w' &&& 255#32) (s := []) rfl h0
  by_cases hk : (cE - 1) % 16 = 13
  · have hkL : (VALUE (UInt8.ofNat (cE - 1)) == 13) = true := by
      rw [beq_iff_eq, ← UInt8.toNat_inj, VALUE_toNat, UInt8.toNat_ofNat']; simp; omega
    simp only [hkL, if_true, Vector.setE, hs4, dif_pos, hsN, EStateM.bind, EStateM.pure, set,
      EStateM.set, bind, pure] at hm
    injection hm with hfk hgg
    injection hgg with _ hg1
    subst hfk hg1
    have p3 := PosAt.set_kings p2 h4 (UInt8.ofNat (cE - 1)) (by simp; omega)
    rw [show F + 12 + 28 + s = F + 40 + s by omega] at p3
    have p4 := PosAt.set_busyAces p3 (G2.busyAces - 1 <<< UInt8.ofNat s) (by simp; omega)
    rw [show F + 12 + 34 = F + 46 by omega] at p4
    refine ⟨_, w', .i32 (BitVec.ofNat 32 (cE - 1)), z4, z5, .i32 (BitVec.ofNat 32 f2.toNat), z8, z10, z11,
      z13, z14, z18, z22, z23, z24, z25, .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (F + 36 + s)),
      by simp [hM2s], fun a ha => ?_, p4, hd2, ?_⟩
    · simp (disch := omega) only [ByteArray.get!_set!_ne]; exact hM2f a ha
    · apply hpost
      simp only [drainPost6, DL6, DLI6]
      iterate 14 wstep [a44, a46]
      simp only [show decide ((cE - 1) % 16 = 13) = true from decide_eq_true hk, if_true]
      apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl (by decide)
      · iterate 5 wstep
        exact Runs.nil _
      simp only [afterBlock]
      iterate 12 wstep [a44, a46]
      rw [hu2, hf2, hb2, hd1, hw']
      exact hbr _ _ _ rfl
  · have hkL : (VALUE (UInt8.ofNat (cE - 1)) == 13) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := congrArg UInt8.toNat h; rw [VALUE_toNat, UInt8.toNat_ofNat'] at this; simp at this; omega
    simp only [hkL, Bool.false_eq_true, if_false, EStateM.bind, EStateM.pure, set, EStateM.set, bind,
      pure] at hm
    injection hm with hfk hgg
    injection hgg with _ hg1
    subst hfk hg1
    have p4 := PosAt.set_busyAces p2 (G2.busyAces - 1 <<< UInt8.ofNat s) (by simp; omega)
    rw [show F + 12 + 34 = F + 46 by omega] at p4
    refine ⟨_, w', .i32 (BitVec.ofNat 32 (cE - 1)), z4, z5, .i32 (BitVec.ofNat 32 f2.toNat), z8, z10, z11,
      z13, z14, z18, z22, z23, z24, z25, .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (F + 36 + s)),
      by simp [hM2s], fun a ha => ?_, p4, hd2, ?_⟩
    · simp (disch := omega) only [ByteArray.get!_set!_ne]; exact hM2f a ha
    · apply hpost
      simp only [drainPost6, DL6, DLI6]
      iterate 14 wstep [a44, a46]
      simp only [show decide ((cE - 1) % 16 = 13) = false from decide_eq_false hk, Bool.false_eq_true,
        if_false]
      apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
      simp only [afterBlock]
      iterate 12 wstep [a44, a46]
      rw [hu2, hf2, hb2, hd1, hw']
      exact hbr _ _ _ rfl

/-! ## The `busyAces` loop -/

theorem drain_loop6 {σ} (env : Env σ) (st : Store σ) (g : Globals) (F : Nat) (H0 : UInt32)
    (X : Nat → Val) (hwf : WellFormedLayout g) (hF : 2098800 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64)
    (hcd5 : ∀ i (h : i < 64), 1 ≤ i % 16 → i % 16 ≤ 13 → (g.card2depth[i]'h).toNat ≤ 5) :
    ∀ n (game : PosType) (acc : UInt16) (M : ByteArray) (w : BitVec 32)
      (y3 y4 y5 y6 y8 y10 y11 y13 y14 y18 y22 y23 y24 y25 y30 y31 : Val) (accF : UInt16)
      (sF : Globals × PosType),
      drank game < n → SolverInvMerged g game → game.busyAces ≠ 0 →
      w.toNat % 256 = game.busyAces.toNat →
      M.size = st.mem.size → F + 48 ≤ M.size → LayoutAt M g → TablesAt M →
      PosAt M (F + 12) { game with hash := H0 } →
      Lean.Loop.forIn Lean.Loop.mk acc drainBody (g, game) = .ok accF sF →
      ∃ (M' : ByteArray) (w' : BitVec 32)
        (z3 z4 z5 z6 z8 z10 z11 z13 z14 z18 z22 z23 z24 z25 z30 z31 : Val),
        sF.1 = g ∧ sF.2.busyAces = 0 ∧ SolverInvMerged g sF.2 ∧
        M'.size = M.size ∧ (∀ a, a < F + 16 ∨ F + 48 ≤ a → M'.get! a = M.get! a) ∧
        PosAt M' (F + 12) { sF.2 with hash := H0 } ∧
        RunsI env (.loop .empty drainIter6)
          ⟨{ st with mem := M }, DLI6 X F (.i32 w) y3 y4 y5 y6 (.i32 game.hash.toBitVec) y8 y10 y11 y13
            y14 y18 (.i32 (BitVec.ofNat 32 acc.toNat)) y22 y23 y24 y25 y30 y31, []⟩
          (.normal, ⟨{ st with mem := M' }, DLI6 X F (.i32 w') z3 z4 z5 z6 (.i32 sF.2.hash.toBitVec) z8
            z10 z11 z13 z14 z18 (.i32 (BitVec.ofNat 32 accF.toNat)) z22 z23 z24 z25 z30 z31, []⟩) := by
  intro n
  induction n with
  | zero => intro game _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn; omega
  | succ n ih =>
    intro game acc M w y3 y4 y5 y6 y8 y10 y11 y13 y14 y18 y22 y23 y24 y25 y30 y31 accF sF hn hmerged hb0
      hw hMs hMF hlay htab hpos H
    have hb16 : game.busyAces.toNat < 16 := by
      have := hmerged.busyAces_lt16; rwa [UInt8.lt_iff_toNat_lt] at this
    have haces : ∀ i (h : i < 4), (game.aces[i]'h).toNat < 64 ∧ (game.aces[i]'h).toNat % 16 ≤ 13 := by
      intro i hi
      obtain ⟨h1, h2, -⟩ := hmerged.aces_kings_valid ⟨i, hi⟩
      have e : game.aces.get ⟨i, hi⟩ = game.aces[i]'hi := rfl
      rw [e] at h1 h2
      have hs := congrArg UInt8.toNat h1
      rw [SUIT_toNat] at hs
      rw [VALUE_toNat] at h2
      have : (i.toUInt8).toNat = i := by simp; omega
      simp only [Fin.val_mk] at hs
      constructor <;> omega
    obtain ⟨fk, game1, hrun1, hmerged1, hframe1, hdich1, -⟩ := moveAces_merged g game hwf hmerged hb0
    have hrun1' : Solver.moveAces (g, game) = .ok fk (g, game1) := hrun1
    rw [Lean.Loop.forIn_eq_of_monadTail] at H
    simp only [drainBody, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      bne_iff_ne, ne_eq, hb0, not_false_eq_true, reduceIte, hrun1', pure, EStateM.pure] at H
    obtain ⟨M1, w1, z3, z4, z5, z6, z8, z10, z11, z13, z14, z18, z22, z23, z24, z25, z30, z31, hM1s, hM1f,
      hpos1, hw1, hrunI⟩ := drain_iter6 env st g F H0 X hF hsz hpiles hreal hcd5 game game1 fk acc M w
      y3 y4 y5 y6 y8 y10 y11 y13 y14 y18 y22 y23 y24 y25 y30 y31 hb0 hb16 haces hw hMs hMF hlay htab hpos
      hrun1'
    by_cases hz : game1.busyAces = 0
    · -- the drain is done
      rw [Lean.Loop.forIn_eq_of_monadTail] at H
      simp only [drainBody, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hz,
        Bool.false_eq_true, bne_self_eq_false, reduceIte, pure, EStateM.pure] at H
      injection H with hacc hs
      subst hacc hs
      refine ⟨M1, w1, z3, z4, z5, z6, z8, z10, z11, z13, z14, z18, z22, z23, z24, z25, z30, z31, rfl, hz,
        hmerged1, hM1s, hM1f, hpos1, ?_⟩
      rw [if_pos hz] at hrunI
      exact loop_exit0 hrunI
    · -- another suit
      have hdec : drank game1 < drank game := drank_decrease g game game1 hmerged hmerged1 hb0 hframe1 hdich1
      obtain ⟨M', w', u3, u4, u5, u6, u8, u10, u11, u13, u14, u18, u22, u23, u24, u25, u30, u31, h1, h2, h3,
        h4, h5, h6, hrunL⟩ := ih game1 (acc &&& fk) M1 w1 z3 z4 z5 z6 z8 z10 z11 z13 z14 z18 z22 z23 z24 z25
          z30 z31 accF sF (by omega) hmerged1 hz hw1 (by rw [hM1s, hMs]) (by rw [hM1s]; exact hMF)
          (MidSim.LayoutAt.congr hlay hM1s (fun a ha => hM1f a (by omega)))
          (MidSim.TablesAt.congr htab (fun a ha => hM1f a (by omega))) hpos1 H
      refine ⟨M', w', u3, u4, u5, u6, u8, u10, u11, u13, u14, u18, u22, u23, u24, u25, u30, u31, h1, h2, h3,
        by rw [h4, hM1s], fun a ha => by rw [h5 a ha, hM1f a ha], h6, ?_⟩
      rw [if_neg hz] at hrunI
      exact loop_again0 hrunI hrunL

/-! ## The drain behind its `if`: `DrainSim6` -/

/-- A 35-entry locals list with the drain's fixed addresses, as a `DLI6`. -/
theorem ls_DLI6 (ls : List Val) (F : Nat) (v1 v21 : Val) (hlen : ls.length = 35)
    (hl1 : ls[1]? = some v1) (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 (F + 12))))
    (hl17 : ls[17]? = some (.i32 (BitVec.ofNat 32 (F + 16))))
    (hl20 : ls[20]? = some (.i32 (BitVec.ofNat 32 (F + 26)))) (hl21 : ls[21]? = some v21)
    (hl28 : ls[28]? = some (.i32 (BitVec.ofNat 32 (F + 40))))
    (hl29 : ls[29]? = some (.i32 (BitVec.ofNat 32 (F + 36)))) :
    ls = DLI6 (fun k => ls.getD k (.i32 0)) F v1 (ls.getD 3 (.i32 0)) (ls.getD 4 (.i32 0))
      (ls.getD 5 (.i32 0)) (ls.getD 6 (.i32 0)) (ls.getD 7 (.i32 0)) (ls.getD 8 (.i32 0))
      (ls.getD 10 (.i32 0)) (ls.getD 11 (.i32 0)) (ls.getD 13 (.i32 0)) (ls.getD 14 (.i32 0))
      (ls.getD 18 (.i32 0)) v21 (ls.getD 22 (.i32 0)) (ls.getD 23 (.i32 0)) (ls.getD 24 (.i32 0))
      (ls.getD 25 (.i32 0)) (ls.getD 30 (.i32 0)) (ls.getD 31 (.i32 0)) := by
  apply List.ext_getElem? 
  intro i
  by_cases hi : i < 35
  · interval_cases i <;> first
      | (simp only [DLI6, List.getElem?_cons_succ, List.getElem?_cons_zero]; assumption)
      | simp [DLI6, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hlen]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [DLI6]; omega)]

/-- **Func 6's drain** refines the Lean drain loop: `Func6DrainSpec.DrainSim6`. -/
theorem drain_sim6 : Func6DrainSpec.DrainSim6 := by
  intro σ env st g F6 game acc M ls accF sF hwf hF6 hsz hpiles hreal hmerged hMs hMF hlay htab hpos hlen
    hl1 hl2 hl17 hl20 hl21 hl28 hl29 H
  obtain ⟨F, rfl⟩ : ∃ F, F6 = F + 12 := ⟨F6 - 12, by omega⟩
  rw [show F + 12 + 4 = F + 16 by omega] at hl17
  rw [show F + 12 + 14 = F + 26 by omega] at hl20
  rw [show F + 12 + 28 = F + 40 by omega] at hl28
  rw [show F + 12 + 24 = F + 36 by omega] at hl29
  have hcd5 : ∀ i (h : i < 64), 1 ≤ i % 16 → i % 16 ≤ 13 → (g.card2depth[i]'h).toNat ≤ 5 := by
    intro i h h1 h2
    have hr : ∀ i, i < 64 → 1 ≤ i % 16 → i % 16 ≤ 13 → IsRealCard (UInt8.ofNat i) := by decide
    have := hwf.depth_le (UInt8.ofNat i) (hr i h h1 h2)
    simpa [cardDepth, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show i < 256 by omega), h, Vector.get] using this
  have hpos0 : PosAt M (F + 12) { game with hash := game.hash } := hpos
  by_cases hb0 : game.busyAces = 0
  · -- nothing to drain
    rw [Lean.Loop.forIn_eq_of_monadTail] at H
    simp only [drainBody, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hb0,
      Bool.false_eq_true, bne_self_eq_false, reduceIte, pure, EStateM.pure] at H
    injection H with hacc hs
    subst hacc hs
    refine ⟨M, ls, ?_, hl21, rfl, hmerged, rfl, fun _ _ => rfl, hpos⟩
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by rw [hb0]; rfl) (Runs.nil _)
    exact Runs.nil _
  · rw [ls_DLI6 ls F _ _ hlen hl1 hl2 hl17 hl20 hl21 hl28 hl29]
    generalize (fun k => ls.getD k (.i32 0)) = X
    obtain ⟨M1, w1, z3, z4, z5, z6, z8, z10, z11, z13, z14, z18, z22, z23, z24, z25, z30, z31, hg1, -,
      hmerged1, hM1s, hM1f, hpos1, hrunL⟩ := drain_loop6 env st g F game.hash X hwf (by omega) hsz hpiles
        hreal hcd5 (drank game + 1) game acc M (BitVec.ofNat 32 game.busyAces.toNat) _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ accF sF (by omega) hmerged hb0
        (by rw [BitVec.toNat_ofNat]; have := game.busyAces.toNat_lt; omega) hMs (by omega) hlay htab hpos0 H
    have hpos2 := PosAt.set_hash hpos1 sF.2.hash (by omega)
    have hb0' : BitVec.ofNat 32 game.busyAces.toNat ≠ 0 := by
      intro h; apply hb0; apply UInt8.toNat_inj.1
      have := congrArg BitVec.toNat h; simp at this; simpa using this
    have hhash : BitVec.ofNat 32 (readLE M (F + 12) 4) = game.hash.toBitVec := by
      have := hpos.hash; simp only [u32] at this; rw [this]; simp
    refine ⟨writeLE M1 (F + 12) 4 sF.2.hash.toNat, DLI6 X F (.i32 w1) z3 z4 z5 z6
      (.i32 sF.2.hash.toBitVec) z8 z10 z11 z13 z14 z18 (.i32 (BitVec.ofNat 32 accF.toNat)) z22 z23 z24 z25
      z30 z31, ?_, by simp [DLI6], hg1, hmerged1, by simp [hM1s],
      fun a ha => by rw [writeLE_get!_outside (by omega), hM1f a (by omega)], hpos2⟩
    apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl hb0'
    · simp only [Func6DrainCode.pDrainBody_eq, dHead6, dTail6, DLI6, List.cons_append, List.nil_append,
        List.append_assoc]
      iterate 3 wstep
      rw [hhash]
      refine Runs.cons hrunL ?_
      iterate 3 wstep
      exact Runs.nil _
    · exact Runs.nil _

end Wasm.Func6Drain
