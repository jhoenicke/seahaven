import Seahaven.Wasm.DrainStep

/-!
# Func 8 drain: the foundation walk of `moveAces`

The wasm walk loop (`.loop [.block walkBody]`, rotated: the card check is at the
end) against the Lean `Lean.Loop.forIn Lean.Loop.mk … (moveAcesBody suit)`, in inversion
style: the Lean run is a hypothesis, unfolded one iteration at a time.
-/

namespace Wasm.DrainWalk

open Wasm SolverLayout SolverCode8 CleanupSim DrainMerge DrainStep Solver SolverSpec

set_option linter.unusedSimpArgs false

/-! ## The `Int32` card depth -/

theorem cardDepth_toInt (x y : UInt8) :
    (x.toUInt32.toInt32 + 1 - y.toInt32).toInt = (x.toNat : Int) + 1 - y.toNat := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hxs : (x.toUInt32.toInt32).toInt = (x.toNat : Int) := by
    have hbmod : (x.toUInt32.toInt32).toInt = ((x.toUInt32.toNat : Int)).bmod (2 ^ 32) := by
      show (x.toUInt32.toInt32).toBitVec.toInt = _
      rw [BitVec.toInt_eq_toNat_bmod]; rfl
    rw [hbmod, UInt8.toNat_toUInt32]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hys : (y.toInt32).toInt = (y.toNat : Int) := UInt8.toInt_toInt32 y
  have h1 : (x.toUInt32.toInt32 + 1).toInt = (x.toNat : Int) + 1 := by
    rw [Int32.toInt_add, hxs, Int32.toInt_one]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [Int32.toInt_sub, h1, hys]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem cardDepth_pos (x y : UInt8) :
    (x.toUInt32.toInt32 + 1 - y.toInt32 > 0) ↔ y.toNat ≤ x.toNat := by
  rw [gt_iff_lt, Int32.lt_iff_toInt_lt, cardDepth_toInt, show ((0 : Int32).toInt = 0) from by decide]
  omega

theorem cardDepth_zero (x y : UInt8) :
    ((x.toUInt32.toInt32 + 1 - y.toInt32 == 0) = true) ↔ y.toNat = x.toNat + 1 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have := congrArg Int32.toInt h
    rw [cardDepth_toInt, show ((0 : Int32).toInt = 0) from by decide] at this
    omega
  · intro h
    apply Int32.toInt_inj.mp
    rw [cardDepth_toInt, show ((0 : Int32).toInt = 0) from by decide]
    omega

/-! ## The card check `(card & 14) == 14` -/

theorem land14_eq (x : Nat) : x &&& 14 = (x % 16) &&& 14 := by
  rw [← land_15, Nat.and_assoc]; rfl

theorem land14_iff (x : Nat) : (x &&& 14 = 14 ↔ 14 ≤ x % 16) := by
  rw [land14_eq]
  have : ∀ y, y < 16 → (y &&& 14 = 14 ↔ 14 ≤ y) := by decide
  exact this _ (Nat.mod_lt _ (by omega))

theorem land14_le (x : Nat) : x &&& 14 ≤ 14 := Nat.and_le_right

/-! ## Loops with an empty block type, entered with an empty stack -/

theorem loop_exit0 {σ} {env : Env σ} {body : List Instr} {st st' : Store σ} {ls ls' : List Val}
    (h : Runs env body ⟨st, ls, []⟩ (.normal, ⟨st', ls', []⟩)) :
    RunsI env (.loop .empty body) ⟨st, ls, []⟩ (.normal, ⟨st', ls', []⟩) :=
  RunsI.of_eq (RunsI.loop_exit (c := ⟨st, ls, []⟩) (np := 0) (nr := 0) rfl h) rfl

theorem loop_again0 {σ} {env : Env σ} {body : List Instr} {st st' : Store σ} {ls ls' : List Val}
    {r : Signal × Cfg σ} (h : Runs env body ⟨st, ls, []⟩ (.br 0, ⟨st', ls', []⟩))
    (hr : RunsI env (.loop .empty body) ⟨st', ls', []⟩ r) :
    RunsI env (.loop .empty body) ⟨st, ls, []⟩ r :=
  RunsI.loop_again (c := ⟨st, ls, []⟩) (np := 0) (nr := 0) rfl h hr

/-! ## The walk loop -/

/-- The end of the walk: the Lean result `r` and the wasm state after the loop. -/
def WalkEnd {σ} (env : Env σ) (st : Store σ) (g : Globals) (F s : Nat) (H0 : UInt32)
    (x0 x16 x23 : Val) (M : ByteArray) (init : List Val) (r : MoveAcesAcc)
    (st' : Globals × PosType) : Prop :=
  ∃ (cE : Nat) (M' : ByteArray) (z1 z3 z7 z9 z10 z11 z12 z14 z18 z19 z20 z25 : Val),
    r.2.1 = g ∧ st' = (g, r.2.2.1) ∧ r.2.2.2.1 = UInt8.ofNat cE ∧ 1 ≤ cE ∧ cE ≤ 64 ∧
    M'.size = M.size ∧ (∀ a, a < F + 16 ∨ F + 48 ≤ a → M'.get! a = M.get! a) ∧
    PosAt M' (F + 12) { r.2.2.1 with hash := H0 } ∧
    RunsI env (.loop .empty [.block .empty walkBody]) ⟨{ st with mem := M }, init, []⟩
      (.normal, ⟨{ st with mem := M' }, DL x0 x23 F s z1 z3 (.i32 (BitVec.ofNat 32 r.2.2.2.2.toNat))
        (.i32 r.2.2.1.hash.toBitVec) z7 (.i32 (BitVec.ofNat 32 (cE - 1))) z9 z10 z11 z12 z14 x16
        (.i32 (BitVec.ofNat 32 r.1.toNat)) z18 z19 z20 z25, []⟩)

theorem walk_loop {σ} (env : Env σ) (st : Store σ) (g : Globals) (F : Nat) (suitU32 H0 : UInt32)
    (x0 x16 x23 : Val) (hs : suitU32.toNat < 4) (hF : 2098800 ≤ F) (hsz : st.mem.size < 2 ^ 32)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64)
    (hcd5 : ∀ i (h : i < 64), 1 ≤ i % 16 → i % 16 ≤ 13 → (g.card2depth[i]'h).toNat ≤ 5) :
    ∀ n (c : Nat) (fd : UInt8) (fk : UInt16) (game : PosType) (M : ByteArray)
      (y7 y8 y9 y10 y11 y12 y14 y18 y19 y20 y25 : Val) (r : MoveAcesAcc) (st' : Globals × PosType),
      13 - c % 16 = n → 1 ≤ c % 16 → c % 16 ≤ 13 → c < 64 → fd.toNat < c % 16 →
      M.size = st.mem.size → F + 48 ≤ M.size → LayoutAt M g → TablesAt M →
      PosAt M (F + 12) { game with hash := H0 } →
      Lean.Loop.forIn Lean.Loop.mk (⟨fk, g, game, UInt8.ofNat c, fd⟩ : MoveAcesAcc)
        (moveAcesBody suitU32) (g, game) = .ok r st' →
      WalkEnd env st g F suitU32.toNat H0 x0 x16 x23 M
        (DL x0 x23 F suitU32.toNat (.i32 (BitVec.ofNat 32 (c - 1))) (.i32 (BitVec.ofNat 32 c))
          (.i32 (BitVec.ofNat 32 fd.toNat)) (.i32 game.hash.toBitVec) y7 y8 y9 y10 y11 y12 y14 x16
          (.i32 (BitVec.ofNat 32 fk.toNat)) y18 y19 y20 y25) r st' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c fd fk game M y7 y8 y9 y10 y11 y12 y14 y18 y19 y20 y25 r st' hn hv1 hv13 hc64 hfd hMs hMF
    hlay htab hpos H
  -- the tail of an advancing iteration: next card, then continue or leave
  have tail : ∀ (fk' : UInt16) (game' : PosType) (M' : ByteArray) (fd' : UInt8)
      (t1 t3 t5 t7 t9 t10 t11 t12 t14 t18 t19 t20 t25 : Val),
      fd'.toNat ≤ c % 16 → M'.size = M.size → (∀ a, a < F + 16 ∨ F + 48 ≤ a → M'.get! a = M.get! a) →
      PosAt M' (F + 12) { game' with hash := H0 } →
      Lean.Loop.forIn Lean.Loop.mk (⟨fk', g, game', UInt8.ofNat (c + 1), fd'⟩ : MoveAcesAcc)
        (moveAcesBody suitU32) (g, game') = .ok r st' →
      (∀ r0, Runs env walkTail ⟨{ st with mem := M' }, DL x0 x23 F suitU32.toNat t1 t3 t5
          (.i32 game'.hash.toBitVec) t7 (.i32 (BitVec.ofNat 32 c)) t9 t10 t11 t12 t14 x16
          (.i32 (BitVec.ofNat 32 fk'.toNat)) t18 t19 t20 t25, [.i32 (BitVec.ofNat 32 fd'.toNat)]⟩ r0 →
        Runs env walkBody ⟨{ st with mem := M }, DL x0 x23 F suitU32.toNat
          (.i32 (BitVec.ofNat 32 (c - 1))) (.i32 (BitVec.ofNat 32 c))
          (.i32 (BitVec.ofNat 32 fd.toNat)) (.i32 game.hash.toBitVec) y7 y8 y9 y10 y11 y12 y14 x16
          (.i32 (BitVec.ofNat 32 fk.toNat)) y18 y19 y20 y25, []⟩ r0) →
      WalkEnd env st g F suitU32.toNat H0 x0 x16 x23 M
        (DL x0 x23 F suitU32.toNat (.i32 (BitVec.ofNat 32 (c - 1))) (.i32 (BitVec.ofNat 32 c))
          (.i32 (BitVec.ofNat 32 fd.toNat)) (.i32 game.hash.toBitVec) y7 y8 y9 y10 y11 y12 y14 x16
          (.i32 (BitVec.ofNat 32 fk.toNat)) y18 y19 y20 y25) r st' := by
    intro fk' game' M' fd' t1 t3 t5 t7 t9 t10 t11 t12 t14 t18 t19 t20 t25 hfd' hM's hM'f hpos' H' hb
    have hand := land14_le (c + 1)
    have hfd256 := fd'.toNat_lt
    -- the tail's steps, up to the final `br_if`
    have hsteps : ∀ r0, Runs env [.br_if 1] ⟨{ st with mem := M' }, DL x0 x23 F suitU32.toNat
          (.i32 (BitVec.ofNat 32 c)) (.i32 (BitVec.ofNat 32 (c + 1))) (.i32 (BitVec.ofNat 32 fd'.toNat))
          (.i32 game'.hash.toBitVec) t7 (.i32 (BitVec.ofNat 32 c)) t9 t10 t11 t12 t14 x16
          (.i32 (BitVec.ofNat 32 fk'.toNat)) t18 t19 t20 t25,
          [.i32 (if decide ((c + 1) &&& 14 ≠ 14) = true then 1 else 0)]⟩ r0 →
        Runs env walkBody ⟨{ st with mem := M }, DL x0 x23 F suitU32.toNat
          (.i32 (BitVec.ofNat 32 (c - 1))) (.i32 (BitVec.ofNat 32 c))
          (.i32 (BitVec.ofNat 32 fd.toNat)) (.i32 game.hash.toBitVec) y7 y8 y9 y10 y11 y12 y14 x16
          (.i32 (BitVec.ofNat 32 fk.toNat)) y18 y19 y20 y25, []⟩ r0 := by
      intro r0 hr0
      apply hb
      simp only [DL, walkTail] at hr0 ⊢
      iterate 10 wstep
      exact hr0
    have hlay' : LayoutAt M' g := MidSim.LayoutAt.congr hlay hM's (fun a ha => hM'f a (by omega))
    have htab' : TablesAt M' := MidSim.TablesAt.congr htab (fun a ha => hM'f a (by omega))
    by_cases hnext : (c + 1) % 16 ≤ 13
    · -- the next card is still in the suit: loop again
      have hne : (c + 1) &&& 14 ≠ 14 := by rw [Ne, land14_iff]; omega
      obtain ⟨cE, M'', z1, z3, z7, z9, z10, z11, z12, z14, z18, z19, z20, z25, h1, h2, h3, h4, h5, h6, h7,
        h8, hrun⟩ := ih (13 - (c + 1) % 16) (by omega) (c + 1) fd' fk' game' M' t7
          (.i32 (BitVec.ofNat 32 c)) t9 t10 t11 t12 t14 t18 t19 t20 t25 r st' rfl (by omega) hnext
          (by omega) (by omega) (by rw [hM's, hMs]) (by rw [hM's]; exact hMF) hlay' htab' hpos' H'
      refine ⟨cE, M'', z1, z3, z7, z9, z10, z11, z12, z14, z18, z19, z20, z25, h1, h2, h3, h4, h5,
        by rw [h6, hM's], fun a ha => by rw [h7 a ha, hM'f a ha], h8, ?_⟩
      rw [Nat.add_sub_cancel] at hrun
      have hbody : Runs env [.block .empty walkBody] ⟨{ st with mem := M }, DL x0 x23 F suitU32.toNat
          (.i32 (BitVec.ofNat 32 (c - 1))) (.i32 (BitVec.ofNat 32 c))
          (.i32 (BitVec.ofNat 32 fd.toNat)) (.i32 game.hash.toBitVec) y7 y8 y9 y10 y11 y12 y14 x16
          (.i32 (BitVec.ofNat 32 fk.toNat)) y18 y19 y20 y25, []⟩
          (.br 0, ⟨{ st with mem := M' }, DL x0 x23 F suitU32.toNat
          (.i32 (BitVec.ofNat 32 c)) (.i32 (BitVec.ofNat 32 (c + 1))) (.i32 (BitVec.ofNat 32 fd'.toNat))
          (.i32 game'.hash.toBitVec) t7 (.i32 (BitVec.ofNat 32 c)) t9 t10 t11 t12 t14 x16
          (.i32 (BitVec.ofNat 32 fk'.toNat)) t18 t19 t20 t25, []⟩) := by
        apply Runs.block_head (np := 0) (nr := 0) (by rfl)
        · exact hsteps _ (Runs.br_if_taken (v := 1) (s := []) (by simp [hne]) (by decide))
        · rfl
      exact loop_again0 hbody hrun
    · -- the suit is done: leave the loop
      have heq : (c + 1) &&& 14 = 14 := by rw [land14_iff]; omega
      have hvl : ¬ VALUE (UInt8.ofNat (c + 1)) ≤ 13 := by
        rw [UInt8.le_iff_toNat_le, VALUE_toNat, UInt8.toNat_ofNat']; simp; omega
      rw [Lean.Loop.forIn_eq_of_monadTail] at H'
      simp only [moveAcesBody, hvl, bind, EStateM.bind, pure, EStateM.pure, reduceIte] at H'
      injection H' with hr hst
      subst hr hst
      refine ⟨c + 1, M', .i32 (BitVec.ofNat 32 c), .i32 (BitVec.ofNat 32 (c + 1)), t7, t9, t10, t11, t12,
        t14, t18, t19, t20, t25, rfl, rfl, rfl, by omega, by omega, hM's, hM'f, hpos', ?_⟩
      simp only [Nat.add_sub_cancel]
      have hbody : Runs env [.block .empty walkBody] ⟨{ st with mem := M }, DL x0 x23 F suitU32.toNat
          (.i32 (BitVec.ofNat 32 (c - 1))) (.i32 (BitVec.ofNat 32 c))
          (.i32 (BitVec.ofNat 32 fd.toNat)) (.i32 game.hash.toBitVec) y7 y8 y9 y10 y11 y12 y14 x16
          (.i32 (BitVec.ofNat 32 fk.toNat)) y18 y19 y20 y25, []⟩
          (.normal, ⟨{ st with mem := M' }, DL x0 x23 F suitU32.toNat
          (.i32 (BitVec.ofNat 32 c)) (.i32 (BitVec.ofNat 32 (c + 1))) (.i32 (BitVec.ofNat 32 fd'.toNat))
          (.i32 game'.hash.toBitVec) t7 (.i32 (BitVec.ofNat 32 c)) t9 t10 t11 t12 t14 x16
          (.i32 (BitVec.ofNat 32 fk'.toNat)) t18 t19 t20 t25, []⟩) := by
        apply Runs.block_head (np := 0) (nr := 0) (by rfl)
        · exact hsteps _ (Runs.br_if_not (s := []) (by simp [heq]) (Runs.nil _))
        · exact Runs.nil _
      exact loop_exit0 hbody
  -- one Lean iteration
  have hc' : (UInt8.ofNat c).toUInt32.toNat = c := by
    rw [UInt8.toNat_toUInt32, UInt8.toNat_ofNat']; omega
  have hvl : VALUE (UInt8.ofNat c) ≤ 13 := by
    rw [UInt8.le_iff_toNat_le, VALUE_toNat, UInt8.toNat_ofNat']; simp; omega
  have hc64' : (UInt8.ofNat c).toUInt32.toNat < 64 := by rw [hc']; exact hc64
  rw [Lean.Loop.forIn_eq_of_monadTail] at H
  simp only [moveAcesBody, hvl, bind, EStateM.bind, pure, EStateM.pure, Vector.getE, getElem?_pos,
    hc64', reduceIte] at H
  simp only [hc'] at H
  generalize hpile8 : g.card2pile[c]'hc64 = pile8 at H
  have hp10 : pile8.toUInt32.toNat < 10 := by subst hpile8; exact hpiles c hc64
  simp only [getElem?_pos, hp10] at H
  generalize hcd1 : g.card2depth[c]'hc64 = cd1 at H
  generalize hcd2 : game.pileDepth[pile8.toUInt32.toNat]'hp10 = cd2 at H
  simp only [EStateM.pure] at H
  -- the same values in the wasm memory
  have hmcd : (M.get! (c + 2098688)).toNat = cd1.toNat := by
    have := hlay.card2depth c hc64
    simp only [u8, readLE_one, card2depthAddr] at this
    rw [show c + 2098688 = 2098688 + c by omega, this, hcd1]
  have hmcp : (M.get! (c + 2098624)).toNat = pile8.toNat := by
    have := hlay.card2pile c hc64
    simp only [u8, readLE_one, card2pileAddr] at this
    rw [show c + 2098624 = 2098624 + c by omega, this, hpile8]
  have hmpd : (M.get! (F + 16 + pile8.toNat)).toNat = cd2.toNat := by
    have := hpos.pileDepth pile8.toUInt32.toNat hp10
    simp only [u8, readLE_one] at this
    rw [show F + 16 + pile8.toNat = F + 12 + 4 + pile8.toUInt32.toNat from by
      rw [UInt8.toNat_toUInt32], this, hcd2]
  have hcd1_256 := cd1.toNat_lt
  have hcd2_256 := cd2.toNat_lt
  have hp8 : pile8.toNat < 10 := hp10
  -- the wasm iteration up to the `if`
  have hhead : ∀ (thn els : List Instr) r0, Runs env (.if_ (.val .i32) thn els :: walkTail)
      ⟨{ st with mem := M }, DL x0 x23 F suitU32.toNat (.i32 (BitVec.ofNat 32 (c - 1)))
        (.i32 (BitVec.ofNat 32 cd1.toNat)) (.i32 (BitVec.ofNat 32 fd.toNat)) (.i32 game.hash.toBitVec)
        y7 (.i32 (BitVec.ofNat 32 c)) (.i32 (BitVec.ofNat 32 cd2.toNat)) y10 y11 y12 y14 x16
        (.i32 (BitVec.ofNat 32 fk.toNat)) (.i32 (BitVec.ofNat 32 pile8.toNat))
        (.i32 (BitVec.ofNat 32 (F + 16 + pile8.toNat))) y20 y25,
        [.i32 (if decide (cd2.toNat ≤ cd1.toNat) = true then 1 else 0)]⟩ r0 →
      Runs env (cardHead ++ [.if_ (.val .i32) thn els] ++ walkTail)
      ⟨{ st with mem := M }, DL x0 x23 F suitU32.toNat (.i32 (BitVec.ofNat 32 (c - 1)))
        (.i32 (BitVec.ofNat 32 c)) (.i32 (BitVec.ofNat 32 fd.toNat)) (.i32 game.hash.toBitVec) y7 y8 y9
        y10 y11 y12 y14 x16 (.i32 (BitVec.ofNat 32 fk.toNat)) y18 y19 y20 y25, []⟩ r0 := by
    intro thn els r0 hr0
    simp only [DL, cardHead, List.cons_append, List.nil_append, List.append_assoc] at hr0 ⊢
    iterate 3 wstep
    rw [hmcd]
    iterate 4 wstep
    rw [hmcp]
    iterate 4 wstep
    rw [hmpd]
    iterate 2 wstep
    exact hr0
  have hc1 : UInt8.ofNat c + 1 = UInt8.ofNat (c + 1) := by
    apply UInt8.toNat_inj.1
    rw [UInt8.toNat_add, UInt8.toNat_ofNat', UInt8.toNat_ofNat']; simp
  rcases Nat.lt_or_ge cd1.toNat cd2.toNat with hlt | hfree
  · rcases Nat.lt_or_ge (cd1.toNat + 1) cd2.toNat with hbur | hon
    · -- the card is buried: the walk stops
      have hnp : ¬ (cd1.toInt32 + 1 - cd2.toInt32 > 0) := fun h => by
        have := (cardDepth_pos cd1 cd2).1 h; omega
      have hnz : ¬ ((cd1.toInt32 + 1 - cd2.toInt32 == 0) = true) := fun h => by
        have := (cardDepth_zero cd1 cd2).1 h; omega
      simp only [hnp, hnz, reduceIte, Bool.false_eq_true] at H
      injection H with hr hst
      subst hr hst
      refine ⟨c, M, .i32 (BitVec.ofNat 32 (c - 1)), .i32 (BitVec.ofNat 32 cd1.toNat), y7,
        .i32 (BitVec.ofNat 32 cd2.toNat), y10, y11, y12, y14, .i32 (BitVec.ofNat 32 pile8.toNat),
        .i32 (BitVec.ofNat 32 (F + 16 + pile8.toNat)), y20, y25, rfl, rfl, rfl, by omega, by omega, rfl,
        fun _ _ => rfl, hpos, ?_⟩
      apply loop_exit0
      apply Runs.block_head (np := 0) (nr := 0) (by rfl)
      · simp only [walkBody]
        apply hhead
        simp only [show decide (cd2.toNat ≤ cd1.toNat) = false from decide_eq_false (by omega),
          Bool.false_eq_true, if_false]
        apply Runs.if_head_else (np := 0) (nr := 1) (s := []) (by rfl) rfl
        · simp only [notFree, buriedIf, DL, List.cons_append, List.nil_append, List.append_assoc]
          iterate 5 wstep
          simp only [show decide (cd2.toNat ≠ cd1.toNat + 1) = true from decide_eq_true (by omega),
            if_true]
          apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl (by decide)
          · iterate 2 wstep
            exact Runs.br_head _
          · rfl
        · rfl
      · exact Runs.nil _
    · -- the card is on top of its pile
      have hon' : cd2.toNat = cd1.toNat + 1 := by omega
      have hnp : ¬ (cd1.toInt32 + 1 - cd2.toInt32 > 0) := fun h => by
        have := (cardDepth_pos cd1 cd2).1 h; omega
      have hz : (cd1.toInt32 + 1 - cd2.toInt32 == 0) = true := (cardDepth_zero cd1 cd2).2 hon'
      simp only [hnp, hz, reduceIte, Vector.setE, hs, dif_pos, EStateM.bind, EStateM.pure, set,
        EStateM.set, getElem?_pos, pure] at H
      rw [show removeFlute pile8.toUInt32 (g, { game with aces := game.aces.set suitU32.toNat (UInt8.ofNat c) hs })
        = cleanupPile pile8.toUInt32 (g, removeFlutePre pile8.toUInt32 hp10
            { game with aces := game.aces.set suitU32.toNat (UInt8.ofNat c) hs }) from
        removeFlute_eq _ _ _ hp10] at H
      have hpdEq : (game.pileDepth[pile8.toUInt32.toNat]'hp10).toNat = cd1.toNat + 1 := by
        rw [hcd2]; exact hon'
      -- the on-top run, empty pile or not
      have hOT : ∃ fk1 game1 M', (cleanupPile pile8.toUInt32).run (g, removeFlutePre pile8.toUInt32 hp10
            { game with aces := game.aces.set suitU32.toNat (UInt8.ofNat c) hs }) = .ok fk1 (g, game1) ∧
          M'.size = M.size ∧ (∀ a, a < F + 16 ∨ F + 48 ≤ a → M'.get! a = M.get! a) ∧
          PosAt M' (F + 12) { game1 with hash := H0 } ∧
          ∃ z1 z3 z5 z7 z9 z10 z11 z12 z14 z18 z19 z20 z25,
            Runs env (onTopStores ++ [.block (.val .i32) cleanupBlk] ++ onTopPost)
              ⟨{ st with mem := M }, DL x0 x23 F suitU32.toNat (.i32 (BitVec.ofNat 32 (c - 1)))
                (.i32 (BitVec.ofNat 32 cd1.toNat)) (.i32 (BitVec.ofNat 32 fd.toNat)) (.i32 game.hash.toBitVec)
                y7 (.i32 (BitVec.ofNat 32 c)) (.i32 (BitVec.ofNat 32 cd2.toNat)) y10 y11 y12 y14 x16
                (.i32 (BitVec.ofNat 32 fk.toNat)) (.i32 (BitVec.ofNat 32 pile8.toNat))
                (.i32 (BitVec.ofNat 32 (F + 16 + pile8.toNat))) y20 y25, []⟩
              (.normal, ⟨{ st with mem := M' }, DL x0 x23 F suitU32.toNat z1 z3 z5 (.i32 game1.hash.toBitVec) z7
                (.i32 (BitVec.ofNat 32 c)) z9 z10 z11 z12 z14 x16 (.i32 (BitVec.ofNat 32 (fk &&& fk1).toNat))
                z18 z19 z20 z25, [.i32 0]⟩) := by
        rw [hon']
        by_cases hcd0 : cd1.toNat = 0
        · rw [hcd0]
          exact ontop_empty env { st with mem := M } g game _ F c suitU32.toNat pile8.toUInt32 H0 fk x0
            (.i32 (BitVec.ofNat 32 fd.toNat)) x16 x23 (.i32 (BitVec.ofNat 32 (c - 1))) y7 y10 y11 y12 y14 y20 y25
            htab hpos hF hMF (by simp only; rw [hMs]; exact hsz) hc64 hs hp10 rfl (by rw [hpdEq, hcd0])
        · exact ontop_nonempty env { st with mem := M } g game _ F c suitU32.toNat cd1.toNat pile8.toUInt32 H0
            fk x0 (.i32 (BitVec.ofNat 32 fd.toNat)) x16 x23 (.i32 (BitVec.ofNat 32 (c - 1))) y7 y10 y11 y12 y14
            y20 y25 hlay htab hpos hF hMF (by simp only; rw [hMs]; exact hsz) hpiles hreal hc64 hs hp10
            (by omega) (by rw [← hcd1]; exact hcd5 c hc64 hv1 hv13) rfl hpdEq
      obtain ⟨fk1, game1, M', hrunL, hM's, hM'f, hpos', z1, z3, z5, z7, z9, z10, z11, z12, z14, z18, z19, z20,
        z25, hW⟩ := hOT
      rw [show cleanupPile pile8.toUInt32 (g, removeFlutePre pile8.toUInt32 hp10
            { game with aces := game.aces.set suitU32.toNat (UInt8.ofNat c) hs }) = .ok fk1 (g, game1)
          from hrunL] at H
      simp only [get, getThe, MonadStateOf.get, EStateM.get] at H
      rw [hc1] at H
      refine tail (fk &&& fk1) game1 M' 0 z1 z3 z5 z7 z9 z10 z11 z12 z14 z18 z19 z20 z25 (by simp) hM's hM'f
        hpos' H ?_
      intro r0 hr0
      simp only [walkBody]
      apply hhead
      simp only [show decide (cd2.toNat ≤ cd1.toNat) = false from decide_eq_false (by omega),
        Bool.false_eq_true, if_false]
      apply Runs.if_head_else (np := 0) (nr := 1) (s := []) (by rfl) rfl
      · simp only [notFree, buriedIf, List.append_assoc, List.cons_append, List.nil_append] at hW ⊢
        simp only [DL] at hW ⊢
        iterate 5 wstep
        simp only [show decide (cd2.toNat ≠ cd1.toNat + 1) = false from decide_eq_false (by omega),
          Bool.false_eq_true, if_false]
        apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
        simp only [afterBlock]
        exact hW
      · simp only [afterBlock]
        exact hr0
  · -- the card is free: count it
    have hp' : cd1.toInt32 + 1 - cd2.toInt32 > 0 := (cardDepth_pos cd1 cd2).2 hfree
    simp only [hp', reduceIte] at H
    rw [hc1] at H
    have hfd1 : (fd + 1).toNat = fd.toNat + 1 := by
      rw [UInt8.toNat_add]; simp; omega
    refine tail fk game M (fd + 1) (.i32 (BitVec.ofNat 32 (c - 1))) (.i32 (BitVec.ofNat 32 cd1.toNat))
      (.i32 (BitVec.ofNat 32 fd.toNat)) y7 (.i32 (BitVec.ofNat 32 cd2.toNat)) y10 y11 y12 y14
      (.i32 (BitVec.ofNat 32 pile8.toNat)) (.i32 (BitVec.ofNat 32 (F + 16 + pile8.toNat))) y20 y25
      (by omega) rfl (fun _ _ => rfl) hpos H ?_
    intro r0 hr0
    simp only [walkBody]
    apply hhead
    simp only [show decide (cd2.toNat ≤ cd1.toNat) = true from decide_eq_true hfree, if_true]
    apply Runs.if_head_then (np := 0) (nr := 1) (s := []) (by rfl) rfl (by decide)
    · simp only [DL]
      iterate 3 wstep
      exact Runs.nil _
    · simp only [afterBlock]
      rw [hfd1] at hr0
      exact hr0

end Wasm.DrainWalk
