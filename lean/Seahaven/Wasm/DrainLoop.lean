import Seahaven.Wasm.DrainWalk

/-!
# Func 8 drain: one `moveAces`, and the `busyAces` loop
-/

namespace Wasm.DrainLoop

open Wasm SolverLayout SolverCode8 CleanupSim DrainMerge DrainStep DrainWalk Solver SolverSpec

set_option linter.unusedSimpArgs false

/-! ## `ctz`: the wasm instruction and `Solver.ctz` -/

theorem div2_mod_pow (x j : Nat) : x / 2 % 2 ^ j = x % 2 ^ (j + 1) / 2 := by
  rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]

theorem nctz_go : ∀ j k x acc, j < k → x % 2 ^ (j + 1) = 2 ^ j → Num.ctz.go k x acc = acc + j := by
  intro j
  induction j with
  | zero =>
    intro k x acc hk hx
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero] at hx
    simp [Num.ctz.go, hx]
  | succ j ih =>
    intro k x acc hk hx
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h2 : x % 2 = 0 := by
      have hd : 2 ∣ 2 ^ (j + 1 + 1) := ⟨2 ^ (j + 1), by rw [Nat.pow_succ 2 (j + 1)]; exact Nat.mul_comm _ _⟩
      rw [← Nat.mod_mod_of_dvd x hd, hx, Nat.pow_succ, Nat.mul_mod_left]
    have hx' : x / 2 % 2 ^ (j + 1) = 2 ^ j := by
      rw [div2_mod_pow, hx, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    simp only [Num.ctz.go, h2, show ¬ (0 = 1) from by omega, if_false]
    rw [ih k (x / 2) (acc + 1) (by omega) hx']
    omega

theorem sctz_go : ∀ j n v, v % 2 ^ (j + 1) = 2 ^ j → Solver.ctz.go n v = n + j := by
  intro j
  induction j with
  | zero =>
    intro n v hv
    simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero] at hv
    rw [Solver.ctz.go]; simp [hv]
  | succ j ih =>
    intro n v hv
    have h2 : v % 2 = 0 := by
      have hd : 2 ∣ 2 ^ (j + 1 + 1) := ⟨2 ^ (j + 1), by rw [Nat.pow_succ 2 (j + 1)]; exact Nat.mul_comm _ _⟩
      rw [← Nat.mod_mod_of_dvd v hd, hv, Nat.pow_succ, Nat.mul_mod_left]
    have hv0 : v ≠ 0 := by
      intro h; subst h; have := Nat.two_pow_pos (j + 1); simp at hv; omega
    have hv' : v / 2 % 2 ^ (j + 1) = 2 ^ j := by
      rw [div2_mod_pow, hv, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    rw [Solver.ctz.go]
    simp only [h2, hv0, beq_iff_eq, show ¬ (0 = 1) from by omega, if_false]
    rw [ih (n + 1) (v / 2) hv']
    omega

theorem ctz_wasm (w : BitVec 32) (b : UInt8) (hb : b ≠ 0) (h16 : b.toNat < 16)
    (hw : w.toNat % 256 = b.toNat) : Num.ctz w = Solver.ctz b := by
  have hb0 : b.toNat ≠ 0 := fun h => hb (UInt8.toNat_inj.1 (by rw [h]; rfl))
  obtain ⟨j, hj4, hj⟩ : ∃ j, j < 4 ∧ b.toNat % 2 ^ (j + 1) = 2 ^ j := by
    have : ∀ t, t < 16 → t ≠ 0 → ∃ j, j < 4 ∧ t % 2 ^ (j + 1) = 2 ^ j := by decide
    exact this _ h16 hb0
  have hwj : w.toNat % 2 ^ (j + 1) = 2 ^ j := by
    have hd : 2 ^ (j + 1) ∣ 256 := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl]; exact Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hd, hw, hj]
  unfold Num.ctz Solver.ctz
  rw [nctz_go j 32 _ 0 (by omega) hwj, sctz_go j 0 _ hj]

/-! ## `busyAces -= 1 << suit`, as the wasm computes it -/

theorem busy_dec (b : UInt8) (s : Nat) (hs : s < 4) :
    UInt8.ofNat ((b.toNat + (4294967295#32 <<< s).toNat) % 4294967296) = b - 1 <<< UInt8.ofNat s ∧
    (BitVec.ofNat 32 b.toNat + 4294967295#32 <<< s).toNat % 256 = (b - 1 <<< UInt8.ofNat s).toNat ∧
    (BitVec.ofNat 32 b.toNat + 4294967295#32 <<< s &&& 255#32).toNat =
      (BitVec.ofNat 32 b.toNat + 4294967295#32 <<< s).toNat % 256 := by
  have hsh : (4294967295#32 <<< s).toNat = 4294967296 - 2 ^ s ∧
      ((1 : UInt8) <<< UInt8.ofNat s).toNat = 2 ^ s ∧ 2 ^ s ≤ 8 ∧ 1 ≤ 2 ^ s := by
    interval_cases s <;> decide
  obtain ⟨h1, h2, h3, h4⟩ := hsh
  have hb := b.toNat_lt
  generalize 2 ^ s = t at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.1
    rw [UInt8.toNat_ofNat', UInt8.toNat_sub, h2, h1]
    omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, UInt8.toNat_sub, h2]
    omega
  · rw [BitVec.toNat_and, show (255#32).toNat = 255 from rfl, land_255]

/-! ## One `moveAces` -/

theorem drain_iter {σ} (env : Env σ) (st : Store σ) (g : Globals) (F : Nat) (H0 : UInt32)
    (x0 x23 : Val) (hF : 2098800 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64)
    (hcd5 : ∀ i (h : i < 64), 1 ≤ i % 16 → i % 16 ≤ 13 → (g.card2depth[i]'h).toNat ≤ 5)
    (game game1 : PosType) (fk acc : UInt16) (M : ByteArray) (w : BitVec 32)
    (y1 y5 y7 y8 y9 y10 y11 y12 y14 y17 y18 y19 y20 y21 y22 y25 : Val)
    (hb0 : game.busyAces ≠ 0) (hb16 : game.busyAces.toNat < 16)
    (haces : ∀ i (h : i < 4), (game.aces[i]'h).toNat < 64 ∧ (game.aces[i]'h).toNat % 16 ≤ 13)
    (hw : w.toNat % 256 = game.busyAces.toNat)
    (hMs : M.size = st.mem.size) (hMF : F + 48 ≤ M.size) (hlay : LayoutAt M g) (htab : TablesAt M)
    (hpos : PosAt M (F + 12) { game with hash := H0 })
    (hm : moveAces (g, game) = .ok fk (g, game1)) :
    ∃ (M' : ByteArray) (w' : BitVec 32) (z1 z5 z7 z8 z9 z10 z11 z12 z14 z17 z18 z19 z20 z21 z22 z25 : Val),
      M'.size = M.size ∧ (∀ a, a < F + 16 ∨ F + 48 ≤ a → M'.get! a = M.get! a) ∧
      PosAt M' (F + 12) { game1 with hash := H0 } ∧ w'.toNat % 256 = game1.busyAces.toNat ∧
      Runs env drainIter
        ⟨{ st with mem := M }, [x0, y1, .i32 (BitVec.ofNat 32 F), .i32 w, .i32 (BitVec.ofNat 32 (F + 16)),
          y5, .i32 game.hash.toBitVec, y7, y8, y9, y10, y11, y12, .i32 (BitVec.ofNat 32 (F + 36)), y14,
          .i32 (BitVec.ofNat 32 (F + 40)), .i32 (BitVec.ofNat 32 acc.toNat), y17, y18, y19, y20, y21, y22,
          x23, .i32 (BitVec.ofNat 32 (F + 26)), y25], []⟩
        (if game1.busyAces = 0 then .normal else .br 0,
         ⟨{ st with mem := M' }, [x0, z1, .i32 (BitVec.ofNat 32 F), .i32 w', .i32 (BitVec.ofNat 32 (F + 16)),
          z5, .i32 game1.hash.toBitVec, z7, z8, z9, z10, z11, z12, .i32 (BitVec.ofNat 32 (F + 36)), z14,
          .i32 (BitVec.ofNat 32 (F + 40)), .i32 (BitVec.ofNat 32 (acc &&& fk).toNat), z17, z18, z19, z20,
          z21, z22, x23, .i32 (BitVec.ofNat 32 (F + 26)), z25], []⟩) := by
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
  have hpre : ∀ R, Runs env [.if_ .empty [.local_get 1, .local_set 8, .br 1] [],
        .loop .empty [.block .empty walkBody], .local_get 16, .local_get 17, .binop .i32 .and,
        .local_set 16]
      ⟨{ st with mem := M }, DL x0 x23 F s (.i32 (BitVec.ofNat 32 A.toNat))
        (.i32 (BitVec.ofNat 32 (A.toNat + 1))) (.i32 (BitVec.ofNat 32 0)) (.i32 game.hash.toBitVec) y7 y8 y9
        y10 y11 y12 y14 (.i32 (BitVec.ofNat 32 acc.toNat)) (.i32 (BitVec.ofNat 32 65535)) y18 y19 y20 y25,
        [.i32 (if decide ((A.toNat + 1) &&& 14 = 14) = true then 1 else 0)]⟩ R →
      Runs env walkBlk
      ⟨{ st with mem := M }, [x0, y1, .i32 (BitVec.ofNat 32 F), .i32 w, .i32 (BitVec.ofNat 32 (F + 16)),
          .i32 (BitVec.ofNat 32 0), .i32 game.hash.toBitVec, y7, y8, y9, y10, y11, y12,
          .i32 (BitVec.ofNat 32 (F + 36)), y14, .i32 (BitVec.ofNat 32 (F + 40)),
          .i32 (BitVec.ofNat 32 acc.toNat), .i32 (BitVec.ofNat 32 65535), y18, y19, y20, y21, y22,
          x23, .i32 (BitVec.ofNat 32 (F + 26)), y25], []⟩ R := by
    intro R hR
    simp only [walkBlk, walkPre, DL, List.cons_append, List.nil_append, List.append_assoc] at hR ⊢
    iterate 3 wstep
    rw [show Num.unop IUnOp.ctz w = BitVec.ofNat 32 s by simp only [Num.unop, hctz]]
    iterate 5 wstep
    rw [hAF]
    iterate 7 wstep
    exact hR
  have hfkF : acc &&& (65535 : UInt16) = acc := by rw [UInt16.and_comm]; exact MidSim.ffff_and acc
  -- the walk, entered or not: a common state before the postlude
  have hWB : ∃ (G2 : PosType) (f2 : UInt8) (cE : Nat) (fk2 : UInt16) (M2 : ByteArray)
      (z1 z3 z7 z9 z10 z11 z12 z14 z17 z18 z19 z20 z25 : Val),
      r = (fk2, g, G2, UInt8.ofNat cE, f2) ∧ st' = (g, G2) ∧ 1 ≤ cE ∧ cE ≤ 64 ∧
      M2.size = M.size ∧ (∀ a, a < F + 16 ∨ F + 48 ≤ a → M2.get! a = M.get! a) ∧
      PosAt M2 (F + 12) { G2 with hash := H0 } ∧
      ∀ R, Runs env drainPost ⟨{ st with mem := M2 }, DL x0 x23 F s z1 z3 (.i32 (BitVec.ofNat 32 f2.toNat))
          (.i32 G2.hash.toBitVec) z7 (.i32 (BitVec.ofNat 32 (cE - 1))) z9 z10 z11 z12 z14
          (.i32 (BitVec.ofNat 32 (acc &&& fk2).toNat)) z17 z18 z19 z20 z25, []⟩ R →
        Runs env drainIter
        ⟨{ st with mem := M }, [x0, y1, .i32 (BitVec.ofNat 32 F), .i32 w, .i32 (BitVec.ofNat 32 (F + 16)),
          y5, .i32 game.hash.toBitVec, y7, y8, y9, y10, y11, y12, .i32 (BitVec.ofNat 32 (F + 36)), y14,
          .i32 (BitVec.ofNat 32 (F + 40)), .i32 (BitVec.ofNat 32 acc.toNat), y17, y18, y19, y20, y21, y22,
          x23, .i32 (BitVec.ofNat 32 (F + 26)), y25], []⟩ R := by
    by_cases hskip : 13 < (A.toNat + 1) % 16
    · -- the suit is already complete: no walk
      have hvl : ¬ VALUE (UInt8.ofNat (A.toNat + 1)) ≤ 13 := by
        rw [UInt8.le_iff_toNat_le, VALUE_toNat, UInt8.toNat_ofNat']; simp; omega
      rw [Lean.Loop.forIn_eq_of_monadTail] at hW
      simp only [moveAcesBody, hvl, bind, EStateM.bind, pure, EStateM.pure, reduceIte] at hW
      injection hW with hr hst
      subst hr hst
      refine ⟨game, 0, A.toNat + 1, 65535, M, .i32 (BitVec.ofNat 32 A.toNat),
        .i32 (BitVec.ofNat 32 (A.toNat + 1)), y7, y9, y10, y11, y12, y14, .i32 (BitVec.ofNat 32 65535),
        y18, y19, y20, y25, rfl, rfl, by omega, by omega, rfl, fun _ _ => rfl, hpos, fun R hR => ?_⟩
      rw [hfkF, Nat.add_sub_cancel] at hR
      simp only [drainIter, List.cons_append, List.nil_append]
      iterate 4 wstep
      apply Runs.block_head (np := 0) (nr := 0) (by rfl)
      · apply hpre
        have heq : (A.toNat + 1) &&& 14 = 14 := by rw [land14_iff]; omega
        simp only [heq, decide_true, if_true]
        apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl (by decide)
        · iterate 2 wstep
          exact Runs.br_head _
        · rfl
      · simp only [afterBlock]
        simp only [DL] at hR
        exact hR
    · -- the walk
      have hv1 : 1 ≤ (A.toNat + 1) % 16 := by omega
      obtain ⟨cE, M2, z1, z3, z7, z9, z10, z11, z12, z14, z18, z19, z20, z25, hr1, hst, hcE, hcE1, hcE64,
        hM2s, hM2f, hpos2, hrunW⟩ := walk_loop env st g F (UInt32.ofNat s) H0 x0
        (.i32 (BitVec.ofNat 32 acc.toNat)) x23 hs4 hF hsz hpiles hreal hcd5 _ (A.toNat + 1) 0 65535 game M
        y7 y8 y9 y10 y11 y12 y14 y18 y19 y20 y25 r st' rfl hv1 (by omega) (by omega) (by simp; omega) hMs hMF
        hlay htab hpos hW
      rw [hsN, Nat.add_sub_cancel] at hrunW
      obtain ⟨r1, r2, r3, r4, r5⟩ := r
      simp only at hr1 hst hcE hpos2 hrunW
      subst hr1 hcE hst
      refine ⟨r3, r5, cE, r1, M2, z1, z3, z7, z9, z10, z11, z12, z14, .i32 (BitVec.ofNat 32 r1.toNat),
        z18, z19, z20, z25, rfl, rfl, hcE1, hcE64, hM2s, hM2f, hpos2, fun R hR => ?_⟩
      simp only [drainIter, List.cons_append, List.nil_append]
      iterate 4 wstep
      apply Runs.block_head (np := 0) (nr := 0) (by rfl)
      · apply hpre
        have hne : (A.toNat + 1) &&& 14 ≠ 14 := by rw [Ne, land14_iff]; omega
        simp only [hne, decide_false, Bool.false_eq_true, if_false]
        apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
        simp only [afterBlock]
        refine Runs.cons hrunW ?_
        simp only [DL]
        iterate 4 wstep
        rw [MidSim.and16]
        exact Runs.nil _
      · simp only [afterBlock]
        simp only [DL] at hR
        exact hR
  obtain ⟨G2, f2, cE, fk2, M2, z1, z3, z7, z9, z10, z11, z12, z14, z17, z18, z19, z20, z25, hr, hst, hcE1,
    hcE64, hM2s, hM2f, hpos2, hpost⟩ := hWB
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
    refine ⟨_, w', z1, .i32 (BitVec.ofNat 32 f2.toNat), z7, .i32 (BitVec.ofNat 32 (cE - 1)), z9, z10, z11,
      z12, z14, z17, z18, z19, z20, .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (F + 36 + s)), z25,
      by simp [hM2s], fun a ha => ?_, p4, hd2, ?_⟩
    · simp (disch := omega) only [ByteArray.get!_set!_ne]; exact hM2f a ha
    · apply hpost
      simp only [drainPost, DL]
      iterate 14 wstep
      simp only [show decide ((cE - 1) % 16 = 13) = true from decide_eq_true hk, if_true]
      apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl (by decide)
      · iterate 5 wstep
        exact Runs.nil _
      simp only [afterBlock]
      iterate 12 wstep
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
    refine ⟨_, w', z1, .i32 (BitVec.ofNat 32 f2.toNat), z7, .i32 (BitVec.ofNat 32 (cE - 1)), z9, z10, z11,
      z12, z14, z17, z18, z19, z20, .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (F + 36 + s)), z25,
      by simp [hM2s], fun a ha => ?_, p4, hd2, ?_⟩
    · simp (disch := omega) only [ByteArray.get!_set!_ne]; exact hM2f a ha
    · apply hpost
      simp only [drainPost, DL]
      iterate 14 wstep
      simp only [show decide ((cE - 1) % 16 = 13) = false from decide_eq_false hk, Bool.false_eq_true,
        if_false]
      apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
      simp only [afterBlock]
      iterate 12 wstep
      rw [hu2, hf2, hb2, hd1, hw']
      exact hbr _ _ _ rfl

/-! ## The `busyAces` loop

Termination measure: a copy of `SolverSpecDrain.rank` (private there). -/

def drank (game : PosType) : Nat :=
  ((13 - (VALUE (game.aces.get (0 : Fin 4))).toNat) +
    (13 - (VALUE (game.aces.get (1 : Fin 4))).toNat) +
    (13 - (VALUE (game.aces.get (2 : Fin 4))).toNat) +
    (13 - (VALUE (game.aces.get (3 : Fin 4))).toNat)) * 16 + game.busyAces.toNat

/-- **`rank` strictly decreases across one `moveAces_merged` step.**  Uses
    exactly the dichotomy exposed by `moveAces_merged`'s strengthened
    conclusion: either the processed suit's own ace strictly advances (so the
    sum term drops by `≥ 1`, swamping any change to the `< 16` remainder), or
    the aces are entirely unchanged and `busyAces.toNat` itself strictly
    drops. -/
theorem drank_decrease (g : Globals) (game game1 : PosType)
    (hmerged : SolverInvMerged g game) (hmerged1 : SolverInvMerged g game1)
    (hbusy : game.busyAces ≠ 0)
    (hframe1 : ∀ s : Fin 4, s.val ≠ ctz game.busyAces → game1.aces.get s = game.aces.get s)
    (hdich1 : ∀ s : Fin 4, s.val = ctz game.busyAces →
      (VALUE (game1.aces.get s)).toNat > (VALUE (game.aces.get s)).toNat ∨
      (game1.aces = game.aces ∧ game1.busyAces.toNat < game.busyAces.toNat)) :
    drank game1 < drank game := by
  have hsuit4 : ctz game.busyAces < 4 := ctz_lt_four hmerged.busyAces_lt16 hbusy
  have hb0 : (VALUE (game.aces.get (0 : Fin 4))).toNat ≤ 13 :=
    (hmerged.aces_kings_valid 0).2.1
  have hb1 : (VALUE (game.aces.get (1 : Fin 4))).toNat ≤ 13 :=
    (hmerged.aces_kings_valid 1).2.1
  have hb2 : (VALUE (game.aces.get (2 : Fin 4))).toNat ≤ 13 :=
    (hmerged.aces_kings_valid 2).2.1
  have hb3 : (VALUE (game.aces.get (3 : Fin 4))).toNat ≤ 13 :=
    (hmerged.aces_kings_valid 3).2.1
  have hb0' : (VALUE (game1.aces.get (0 : Fin 4))).toNat ≤ 13 :=
    (hmerged1.aces_kings_valid 0).2.1
  have hb1' : (VALUE (game1.aces.get (1 : Fin 4))).toNat ≤ 13 :=
    (hmerged1.aces_kings_valid 1).2.1
  have hb2' : (VALUE (game1.aces.get (2 : Fin 4))).toNat ≤ 13 :=
    (hmerged1.aces_kings_valid 2).2.1
  have hb3' : (VALUE (game1.aces.get (3 : Fin 4))).toNat ≤ 13 :=
    (hmerged1.aces_kings_valid 3).2.1
  have hbz16 : game1.busyAces.toNat < 16 := by
    have := hmerged1.busyAces_lt16
    rwa [UInt8.lt_iff_toNat_lt, show ((16 : UInt8).toNat = 16) from by decide] at this
  have hcase : ctz game.busyAces = 0 ∨ ctz game.busyAces = 1 ∨ ctz game.busyAces = 2 ∨
      ctz game.busyAces = 3 := by omega
  unfold drank
  rcases hcase with h | h | h | h
  · have hf1 : game1.aces.get (1 : Fin 4) = game.aces.get (1 : Fin 4) := hframe1 1 (by omega)
    have hf2 : game1.aces.get (2 : Fin 4) = game.aces.get (2 : Fin 4) := hframe1 2 (by omega)
    have hf3 : game1.aces.get (3 : Fin 4) = game.aces.get (3 : Fin 4) := hframe1 3 (by omega)
    rw [hf1, hf2, hf3]
    rcases hdich1 0 (by omega) with hv | ⟨haeq, hbdec⟩
    · omega
    · have hf0 : game1.aces.get (0 : Fin 4) = game.aces.get (0 : Fin 4) := by
        rw [haeq]
      rw [hf0]; omega
  · have hf0 : game1.aces.get (0 : Fin 4) = game.aces.get (0 : Fin 4) := hframe1 0 (by omega)
    have hf2 : game1.aces.get (2 : Fin 4) = game.aces.get (2 : Fin 4) := hframe1 2 (by omega)
    have hf3 : game1.aces.get (3 : Fin 4) = game.aces.get (3 : Fin 4) := hframe1 3 (by omega)
    rw [hf0, hf2, hf3]
    rcases hdich1 1 (by omega) with hv | ⟨haeq, hbdec⟩
    · omega
    · have hf1 : game1.aces.get (1 : Fin 4) = game.aces.get (1 : Fin 4) := by
        rw [haeq]
      rw [hf1]; omega
  · have hf0 : game1.aces.get (0 : Fin 4) = game.aces.get (0 : Fin 4) := hframe1 0 (by omega)
    have hf1 : game1.aces.get (1 : Fin 4) = game.aces.get (1 : Fin 4) := hframe1 1 (by omega)
    have hf3 : game1.aces.get (3 : Fin 4) = game.aces.get (3 : Fin 4) := hframe1 3 (by omega)
    rw [hf0, hf1, hf3]
    rcases hdich1 2 (by omega) with hv | ⟨haeq, hbdec⟩
    · omega
    · have hf2 : game1.aces.get (2 : Fin 4) = game.aces.get (2 : Fin 4) := by
        rw [haeq]
      rw [hf2]; omega
  · have hf0 : game1.aces.get (0 : Fin 4) = game.aces.get (0 : Fin 4) := hframe1 0 (by omega)
    have hf1 : game1.aces.get (1 : Fin 4) = game.aces.get (1 : Fin 4) := hframe1 1 (by omega)
    have hf2 : game1.aces.get (2 : Fin 4) = game.aces.get (2 : Fin 4) := hframe1 2 (by omega)
    rw [hf0, hf1, hf2]
    rcases hdich1 3 (by omega) with hv | ⟨haeq, hbdec⟩
    · omega
    · have hf3 : game1.aces.get (3 : Fin 4) = game.aces.get (3 : Fin 4) := by
        rw [haeq]
      rw [hf3]; omega

theorem drain_loop {σ} (env : Env σ) (st : Store σ) (g : Globals) (F : Nat) (H0 : UInt32)
    (x0 x23 : Val) (hwf : WellFormedLayout g) (hF : 2098800 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64)
    (hcd5 : ∀ i (h : i < 64), 1 ≤ i % 16 → i % 16 ≤ 13 → (g.card2depth[i]'h).toNat ≤ 5) :
    ∀ n (game : PosType) (acc : UInt16) (M : ByteArray) (w : BitVec 32)
      (y1 y5 y7 y8 y9 y10 y11 y12 y14 y17 y18 y19 y20 y21 y22 y25 : Val) (accF : UInt16)
      (sF : Globals × PosType),
      drank game < n → SolverInvMerged g game → game.busyAces ≠ 0 →
      w.toNat % 256 = game.busyAces.toNat →
      M.size = st.mem.size → F + 48 ≤ M.size → LayoutAt M g → TablesAt M →
      PosAt M (F + 12) { game with hash := H0 } →
      Lean.Loop.forIn Lean.Loop.mk acc drainBody (g, game) = .ok accF sF →
      ∃ (M' : ByteArray) (w' : BitVec 32) (z1 z5 z7 z8 z9 z10 z11 z12 z14 z17 z18 z19 z20 z21 z22 z25 : Val),
        sF.1 = g ∧ sF.2.busyAces = 0 ∧ SolverInvMerged g sF.2 ∧
        M'.size = M.size ∧ (∀ a, a < F + 16 ∨ F + 48 ≤ a → M'.get! a = M.get! a) ∧
        PosAt M' (F + 12) { sF.2 with hash := H0 } ∧
        RunsI env (.loop .empty drainIter)
          ⟨{ st with mem := M }, [x0, y1, .i32 (BitVec.ofNat 32 F), .i32 w, .i32 (BitVec.ofNat 32 (F + 16)),
            y5, .i32 game.hash.toBitVec, y7, y8, y9, y10, y11, y12, .i32 (BitVec.ofNat 32 (F + 36)), y14,
            .i32 (BitVec.ofNat 32 (F + 40)), .i32 (BitVec.ofNat 32 acc.toNat), y17, y18, y19, y20, y21, y22,
            x23, .i32 (BitVec.ofNat 32 (F + 26)), y25], []⟩
          (.normal, ⟨{ st with mem := M' }, [x0, z1, .i32 (BitVec.ofNat 32 F), .i32 w',
            .i32 (BitVec.ofNat 32 (F + 16)), z5, .i32 sF.2.hash.toBitVec, z7, z8, z9, z10, z11, z12,
            .i32 (BitVec.ofNat 32 (F + 36)), z14, .i32 (BitVec.ofNat 32 (F + 40)),
            .i32 (BitVec.ofNat 32 accF.toNat), z17, z18, z19, z20, z21, z22, x23,
            .i32 (BitVec.ofNat 32 (F + 26)), z25], []⟩) := by
  intro n
  induction n with
  | zero => intro game _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn; omega
  | succ n ih =>
    intro game acc M w y1 y5 y7 y8 y9 y10 y11 y12 y14 y17 y18 y19 y20 y21 y22 y25 accF sF hn hmerged hb0 hw
      hMs hMF hlay htab hpos H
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
    obtain ⟨M1, w1, z1, z5, z7, z8, z9, z10, z11, z12, z14, z17, z18, z19, z20, z21, z22, z25, hM1s, hM1f,
      hpos1, hw1, hrunI⟩ := drain_iter env st g F H0 x0 x23 hF hsz hpiles hreal hcd5 game game1 fk acc M w
      y1 y5 y7 y8 y9 y10 y11 y12 y14 y17 y18 y19 y20 y21 y22 y25 hb0 hb16 haces hw hMs hMF hlay htab hpos
      hrun1'
    by_cases hz : game1.busyAces = 0
    · -- the drain is done
      rw [Lean.Loop.forIn_eq_of_monadTail] at H
      simp only [drainBody, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hz,
        Bool.false_eq_true, bne_self_eq_false, reduceIte, pure, EStateM.pure] at H
      injection H with hacc hs
      subst hacc hs
      refine ⟨M1, w1, z1, z5, z7, z8, z9, z10, z11, z12, z14, z17, z18, z19, z20, z21, z22, z25, rfl, hz,
        hmerged1, hM1s, hM1f, hpos1, ?_⟩
      rw [if_pos hz] at hrunI
      exact loop_exit0 hrunI
    · -- another suit
      have hdec : drank game1 < drank game := drank_decrease g game game1 hmerged hmerged1 hb0 hframe1 hdich1
      obtain ⟨M', w', u1, u5, u7, u8, u9, u10, u11, u12, u14, u17, u18, u19, u20, u21, u22, u25, h1, h2, h3,
        h4, h5, h6, hrunL⟩ := ih game1 (acc &&& fk) M1 w1 z1 z5 z7 z8 z9 z10 z11 z12 z14 z17 z18 z19 z20 z21 z22
          z25 accF sF (by omega) hmerged1 hz hw1 (by rw [hM1s, hMs]) (by rw [hM1s]; exact hMF)
          (MidSim.LayoutAt.congr hlay hM1s (fun a ha => hM1f a (by omega)))
          (MidSim.TablesAt.congr htab (fun a ha => hM1f a (by omega))) hpos1 H
      refine ⟨M', w', u1, u5, u7, u8, u9, u10, u11, u12, u14, u17, u18, u19, u20, u21, u22, u25, h1, h2, h3,
        by rw [h4, hM1s], fun a ha => by rw [h5 a ha, hM1f a ha], h6, ?_⟩
      rw [if_neg hz] at hrunI
      exact loop_again0 hrunI hrunL

/-! ## The drain, behind its `if` -/

theorem PosAt.set_hash {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) (v : UInt32)
    (hsz : P + 36 ≤ M.size) : PosAt (writeLE M P 4 v.toNat) P { G with hash := v } where
  hash := by
    simp only [u32]; rw [readLE_writeLE_four (by omega)]; exact Nat.mod_eq_of_lt v.toNat_lt
  pileDepth j hj := by
    rw [MidSim.u8_congr (writeLE_get!_outside (by omega))]; exact h.pileDepth j hj
  pileFlute j hj := by
    rw [MidSim.u8_congr (writeLE_get!_outside (by omega))]; exact h.pileFlute j hj
  aces j hj := by rw [MidSim.u8_congr (writeLE_get!_outside (by omega))]; exact h.aces j hj
  kings j hj := by rw [MidSim.u8_congr (writeLE_get!_outside (by omega))]; exact h.kings j hj
  usedSpace := by rw [MidSim.u8_congr (writeLE_get!_outside (by omega))]; exact h.usedSpace
  freePiles := by rw [MidSim.u8_congr (writeLE_get!_outside (by omega))]; exact h.freePiles
  busyAces := by rw [MidSim.u8_congr (writeLE_get!_outside (by omega))]; exact h.busyAces

/-- **The `busyAces` drain of function 8** (`if (busyAces) { … }` around `f8drain`)
refines the Lean drain loop `Loop.forIn … drainBody`.  The struct at `F + 12` holds
the Lean position (hash included) before and after. -/
theorem drain_sim {σ} (env : Env σ) (st : Store σ) (g : Globals) (F : Nat)
    (hwf : WellFormedLayout g) (hF : 2098800 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64)
    (hcd5 : ∀ i (h : i < 64), 1 ≤ i % 16 → i % 16 ≤ 13 → (g.card2depth[i]'h).toNat ≤ 5)
    (game : PosType) (acc : UInt16) (M : ByteArray)
    (x0 y1 y5 y7 y8 y9 y10 y11 y12 y14 y17 y18 y19 y20 y21 y22 x23 y24 y25 : Val)
    (accF : UInt16) (sF : Globals × PosType)
    (hmerged : SolverInvMerged g game)
    (hMs : M.size = st.mem.size) (hMF : F + 48 ≤ M.size) (hlay : LayoutAt M g) (htab : TablesAt M)
    (hpos : PosAt M (F + 12) game)
    (H : Lean.Loop.forIn Lean.Loop.mk acc drainBody (g, game) = .ok accF sF) :
    ∃ (M' : ByteArray) (ls : List Val), sF.1 = g ∧ sF.2.busyAces = 0 ∧ SolverInvMerged g sF.2 ∧
      M'.size = M.size ∧ (∀ a, a < F + 12 ∨ F + 48 ≤ a → M'.get! a = M.get! a) ∧
      PosAt M' (F + 12) sF.2 ∧ ls.length = 26 ∧ ls[0]? = some x0 ∧
      ls[2]? = some (.i32 (BitVec.ofNat 32 F)) ∧ ls[6]? = some (.i32 sF.2.hash.toBitVec) ∧
      ls[16]? = some (.i32 (BitVec.ofNat 32 accF.toNat)) ∧
      Runs env [.if_ .empty f8drain []]
        ⟨{ st with mem := M }, [x0, y1, .i32 (BitVec.ofNat 32 F), .i32 (BitVec.ofNat 32 game.busyAces.toNat),
          .i32 (BitVec.ofNat 32 (F + 16)), y5, .i32 game.hash.toBitVec, y7, y8, y9, y10, y11, y12,
          .i32 (BitVec.ofNat 32 (F + 36)), y14, .i32 (BitVec.ofNat 32 (F + 40)),
          .i32 (BitVec.ofNat 32 acc.toNat), y17, y18, y19, y20, y21, y22, x23, y24, y25],
          [.i32 (BitVec.ofNat 32 game.busyAces.toNat)]⟩
        (.normal, ⟨{ st with mem := M' }, ls, []⟩) := by
  have hpos0 : PosAt M (F + 12) { game with hash := game.hash } := hpos
  by_cases hb0 : game.busyAces = 0
  · -- nothing to drain
    rw [Lean.Loop.forIn_eq_of_monadTail] at H
    simp only [drainBody, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hb0,
      Bool.false_eq_true, bne_self_eq_false, reduceIte, pure, EStateM.pure] at H
    injection H with hacc hs
    subst hacc hs
    refine ⟨M, [x0, y1, .i32 (BitVec.ofNat 32 F), .i32 (BitVec.ofNat 32 game.busyAces.toNat),
          .i32 (BitVec.ofNat 32 (F + 16)), y5, .i32 game.hash.toBitVec, y7, y8, y9, y10, y11, y12,
          .i32 (BitVec.ofNat 32 (F + 36)), y14, .i32 (BitVec.ofNat 32 (F + 40)),
          .i32 (BitVec.ofNat 32 acc.toNat), y17, y18, y19, y20, y21, y22, x23, y24, y25],
      rfl, hb0, hmerged, rfl, fun _ _ => rfl, hpos, rfl, rfl, rfl, rfl, rfl, ?_⟩
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by rw [hb0]; rfl) (Runs.nil _)
    exact Runs.nil _
  · obtain ⟨M1, w1, z1, z5, z7, z8, z9, z10, z11, z12, z14, z17, z18, z19, z20, z21, z22, z25, hg1, hbz,
      hmerged1, hM1s, hM1f, hpos1, hrunL⟩ := drain_loop env st g F game.hash x0 x23 hwf hF hsz hpiles hreal
        hcd5 (drank game + 1) game acc M (BitVec.ofNat 32 game.busyAces.toNat) y1 y5 y7 y8 y9 y10 y11 y12
        y14 y17 y18 y19 y20 y21 y22 y25 accF sF (by omega) hmerged hb0
        (by rw [BitVec.toNat_ofNat]; have := game.busyAces.toNat_lt; omega) hMs hMF hlay htab hpos0 H
    have hpos2 := PosAt.set_hash hpos1 sF.2.hash (by omega)
    refine ⟨writeLE M1 (F + 12) 4 sF.2.hash.toNat, [x0, z1, .i32 (BitVec.ofNat 32 F), .i32 w1,
            .i32 (BitVec.ofNat 32 (F + 16)), z5, .i32 sF.2.hash.toBitVec, z7, z8, z9, z10, z11, z12,
            .i32 (BitVec.ofNat 32 (F + 36)), z14, .i32 (BitVec.ofNat 32 (F + 40)),
            .i32 (BitVec.ofNat 32 accF.toNat), z17, z18, z19, z20, z21, z22, x23,
            .i32 (BitVec.ofNat 32 (F + 26)), z25], hg1, hbz, hmerged1, by simp [hM1s],
      fun a ha => by rw [writeLE_get!_outside (by omega), hM1f a (by omega)], hpos2, rfl, rfl, rfl, rfl,
      rfl, ?_⟩
    have hb0' : BitVec.ofNat 32 game.busyAces.toNat ≠ 0 := by
      intro h; apply hb0; apply UInt8.toNat_inj.1
      have := congrArg BitVec.toNat h; simp at this; simpa using this
    apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl hb0'
    · simp only [f8drain_eq]
      iterate 4 wstep
      refine Runs.cons hrunL ?_
      iterate 3 wstep
      rw [show F + 12 = F + 12 from rfl]
      exact Runs.nil _
    · exact Runs.nil _

end Wasm.DrainLoop
