import Seahaven.Wasm.Func6Comp
import Seahaven.Wasm.Func6PileCode
import Seahaven.DestValid

/-!
# Func 6: the inlined `getDestination`

`pDestBody` = `gHead` (the pile's top card `B` and the king of its suit), `gKing`
(`B` is that king: result `10 + suit`), the walk `gWalk` over `B+1, B+2, …` until a card
still in a pile, and `gTail` (`14` unless that card is exactly one below its pile's top).
`gdest_sim` runs it against `getDest_spec'`; `FreeW` is `isFreeCard` read from memory.
-/

namespace Wasm.Func6Dest

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry Func6KS Func6Prologue Func6Comp
  Func6PileCode

def gHead : List Instr :=
  [.local_get 12, .i32_const 5, .binop .i32 .mul, .local_get 4, .binop .i32 .add, .i32_const 2098751,
   .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_tee 1, .local_get 19, .local_get 1, .i32_const 4,
   .binop .i32 .shr_u, .local_tee 4, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .rel .i32 .eq]

def gKing : List Instr := [.local_get 4, .i32_const 10, .binop .i32 .add, .br 1]

def gWalk : List Instr :=
  [.local_get 27, .local_get 1, .i32_const 1, .binop .i32 .add, .local_tee 1, .i32_const 255,
   .binop .i32 .and, .local_tee 4, .load .i32 .w8 false ⟨0, 2098624⟩, .local_tee 3, .binop .i32 .add,
   .load .i32 .w8 false ⟨0, 0⟩, .local_get 4, .load .i32 .w8 false ⟨0, 2098688⟩, .binop .i32 .sub,
   .local_tee 4, .i32_const 0, .rel .i32 .le_s, .br_if 0]

def gTail : List Instr :=
  [.i32_const 14, .local_get 3, .local_get 4, .i32_const 1, .rel .i32 .ne, .select]

theorem pDestBody_eq : pDestBody = gHead ++ [.if_ .empty gKing []] ++ [.loop .empty gWalk] ++ gTail := rfl

theorem sle0_iff (a b : Nat) (ha : a < 256) (hb : b < 256) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b).sle 0#32 = decide (a ≤ b) := by
  have e : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofInt 32 ((a : Int) - b) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt, BitVec.toNat_sub]
    omega
  rw [e]
  simp only [BitVec.sle, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have : (0#32 : BitVec 32).toInt = 0 := by decide
  rw [this]
  simp only [decide_eq_decide]
  omega

theorem gwalk_iter {σ} (env : Env σ) (st : Store σ) (P c0 : Nat) (ls : List Val)
    (hlen : ls.length = 35) (hl1 : ls[1]? = some (.i32 (BitVec.ofNat 32 c0)))
    (hl27 : ls[27]? = some (.i32 (BitVec.ofNat 32 (P + 4))))
    (hc : c0 + 1 < 64) (hP : P + 36 ≤ st.mem.size) (hbig : 2098812 ≤ st.mem.size)
    (hsz : st.mem.size < 2 ^ 32)
    (htp : (st.mem.get! (c0 + 1 + 2098624)).toNat < 10) :
    Runs env gWalk ⟨st, ls, []⟩
      (if (st.mem.get! (P + 4 + (st.mem.get! (c0 + 1 + 2098624)).toNat)).toNat ≤
          (st.mem.get! (c0 + 1 + 2098688)).toNat then .br 0 else .normal,
       ⟨st, (((ls.set 1 (.i32 (BitVec.ofNat 32 (c0 + 1)))).set 4 (.i32 (BitVec.ofNat 32 (c0 + 1)))).set 3
          (.i32 (BitVec.ofNat 32 (st.mem.get! (c0 + 1 + 2098624)).toNat))).set 4
          (.i32 (BitVec.ofNat 32 (st.mem.get! (P + 4 + (st.mem.get! (c0 + 1 + 2098624)).toNat)).toNat -
                 BitVec.ofNat 32 (st.mem.get! (c0 + 1 + 2098688)).toNat)), []⟩) := by
  simp only [gWalk]
  kstep [hl27, hlen]
  kstep [hl1, hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen, sle0_iff _ _ (UInt8.toNat_lt _) (UInt8.toNat_lt _)]
  by_cases hfree : (st.mem.get! (P + 4 + (st.mem.get! (c0 + 1 + 2098624)).toNat)).toNat ≤
      (st.mem.get! (c0 + 1 + 2098688)).toNat
  · simp only [hfree, decide_true, if_true]
    exact Runs.br_if_taken (s := []) rfl (by decide)
  · simp only [hfree, decide_false, if_false, Bool.false_eq_true]
    exact Runs.br_if_not (s := []) rfl (Runs.nil _)

/-- Card `c` is free (no longer in its pile), read from memory. -/
def FreeW (M : ByteArray) (P c : Nat) : Prop :=
  (M.get! (P + 4 + (M.get! (c + 2098624)).toNat)).toNat ≤ (M.get! (c + 2098688)).toNat

theorem gwalk_loop {σ} (env : Env σ) (st : Store σ) (P B n : Nat)
    (hP : P + 36 ≤ st.mem.size) (hbig : 2098812 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hBn : B + n < 64) (htp : ∀ j, j ≤ n → (st.mem.get! (B + j + 2098624)).toNat < 10)
    (hfree : ∀ j, 1 ≤ j → j < n → FreeW st.mem P (B + j)) (hnf : ¬ FreeW st.mem P (B + n)) :
    ∀ k j (ls : List Val), n - j = k → j < n → ls.length = 35 →
      ls[1]? = some (.i32 (BitVec.ofNat 32 (B + j))) →
      ls[27]? = some (.i32 (BitVec.ofNat 32 (P + 4))) →
      ∃ ls' : List Val, Runs env [.loop .empty gWalk] ⟨st, ls, []⟩ (.normal, ⟨st, ls', []⟩) ∧
        ls'.length = 35 ∧
        ls'[3]? = some (.i32 (BitVec.ofNat 32 (st.mem.get! (B + n + 2098624)).toNat)) ∧
        ls'[4]? = some (.i32 (BitVec.ofNat 32 (st.mem.get! (P + 4 + (st.mem.get! (B + n + 2098624)).toNat)).toNat -
                 BitVec.ofNat 32 (st.mem.get! (B + n + 2098688)).toNat)) ∧
        (∀ k, k ≠ 1 → k ≠ 3 → k ≠ 4 → ls'[k]? = ls[k]?) := by
  intro k
  induction k with
  | zero => intro j ls hk hj; omega
  | succ k ih =>
    intro j ls hk hj hlen hl1 hl27
    have R := gwalk_iter env st P (B + j) ls hlen hl1 hl27 (by omega) hP hbig hsz (htp (j + 1) (by omega))
    by_cases hlast : j + 1 = n
    · subst hlast
      rw [if_neg (by simpa [FreeW, Nat.add_assoc] using hnf)] at R
      refine ⟨_, loop_exit0 R (Runs.nil _), by simp [hlen], ?_, ?_, ?_⟩
      · simp [hlen, Nat.add_assoc]
      · simp [hlen, Nat.add_assoc]
      · intro k' h1 h3 h4
        simp [List.getElem?_set, Ne.symm h1, Ne.symm h3, Ne.symm h4]
    · rw [if_pos (by simpa [FreeW, Nat.add_assoc] using hfree (j + 1) (by omega) (by omega))] at R
      obtain ⟨ls', R2, h1, h2, h3, h4⟩ := ih (j + 1)
        ((((ls.set 1 (.i32 (BitVec.ofNat 32 (B + j + 1)))).set 4 (.i32 (BitVec.ofNat 32 (B + j + 1)))).set 3
          (.i32 (BitVec.ofNat 32 (st.mem.get! (B + j + 1 + 2098624)).toNat))).set 4
          (.i32 (BitVec.ofNat 32 (st.mem.get! (P + 4 + (st.mem.get! (B + j + 1 + 2098624)).toNat)).toNat -
                 BitVec.ofNat 32 (st.mem.get! (B + j + 1 + 2098688)).toNat)))
        (by omega) (by omega) (by simp [hlen])
        (by simp [hlen, Nat.add_assoc]) (by simp [List.getElem?_set, hl27])
      refine ⟨ls', loop_again0 R R2, h1, h2, h3, fun k' a b c => ?_⟩
      rw [h4 k' a b c]
      simp [List.getElem?_set, Ne.symm a, Ne.symm b, Ne.symm c]

theorem pft_one_iff (D cd : Nat) (hD : D < 256) (hcd : cd < 256) :
    (BitVec.ofNat 32 D - BitVec.ofNat 32 cd = 1#32) ↔ D = cd + 1 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp [BitVec.toNat_sub] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]
    omega

theorem u8_toUInt32_toInt32_toInt (x : UInt8) : (x.toUInt32.toInt32).toInt = (x.toNat : Int) := by
  have hx := x.toNat_lt
  have hbmod : (x.toUInt32.toInt32).toInt = ((x.toUInt32.toNat : Int)).bmod (2 ^ 32) := by
    show (x.toUInt32.toInt32).toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_bmod]; rfl
  rw [hbmod, UInt8.toNat_toUInt32]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem pftW_toInt (D cd : UInt8) :
    (D.toInt32 - cd.toUInt32.toInt32).toInt = (D.toNat : Int) - cd.toNat := by
  rw [pft_toInt]

theorem pftVal_one_iff (D cd : UInt8) :
    ((D.toInt32 - cd.toUInt32.toInt32 == 1) = true) ↔ D.toNat = cd.toNat + 1 := by
  rw [beq_iff_eq]
  constructor
  · intro e
    have := congrArg Int32.toInt e
    rw [pftW_toInt, show ((1 : Int32).toInt = 1) from by decide] at this
    omega
  · intro h
    apply Int32.toInt_inj.mp
    rw [pftW_toInt, show ((1 : Int32).toInt = 1) from by decide]
    omega

theorem gdest_sim {σ} (env : Env σ) (st : Store σ) (P : Nat) (pu : UInt32) (g : Globals) (p : PosType)
    (ls : List Val) (hwf : WellFormedLayout g) (hcan : IsCanonicalPos g p) (hp : pu.toNat < 10)
    (hd : 0 < (p.pileDepth.get ⟨pu.toNat, hp⟩).toNat)
    (hpos : PosAt st.mem P p) (hlay : LayoutAt st.mem g)
    (hP : P + 36 ≤ st.mem.size) (hbig : 2098812 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hlen : ls.length = 35)
    (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 (p.pileDepth.get ⟨pu.toNat, hp⟩).toNat)))
    (hl12 : ls[12]? = some (.i32 (BitVec.ofNat 32 pu.toNat)))
    (hl19 : ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))))
    (hl27 : ls[27]? = some (.i32 (BitVec.ofNat 32 (P + 4)))) :
    ∃ (toPile : UInt8) (ls' : List Val), getDestination p pu g = .ok toPile g ∧
      Runs env [.block (.val .i32) pDestBody] ⟨st, ls, []⟩
        (.normal, ⟨st, ls', [.i32 (BitVec.ofNat 32 toPile.toNat)]⟩) ∧
      ls'.length = 35 ∧ (∀ k, k ≠ 1 → k ≠ 3 → k ≠ 4 → ls'[k]? = ls[k]?) := by
  have hb5 : (p.pileDepth.get ⟨pu.toNat, hp⟩).toNat - 1 < 5 := by
    have := hcan.toSolverInvMerged.toSolverInvBase.pileDepth_bound ⟨pu.toNat, hp⟩
    omega
  have hspec := getDest_spec' hwf hcan hp hd hb5
  set B := (g.pos2card.get ⟨pu.toNat, hp⟩).get ⟨(p.pileDepth.get ⟨pu.toNat, hp⟩).toNat - 1, hb5⟩ with hBdef
  have hreal : IsRealCard B := hwf.pos2card_real ⟨pu.toNat, hp⟩ ⟨_, hb5⟩
  have hB64 : B.toNat < 64 := by have := hreal.1; have := hreal.2; simp [SUIT_toNat] at *; omega
  have hs4 : B.toNat / 16 < 4 := by omega
  -- the card and its suit's king, in memory
  set d := (p.pileDepth.get ⟨pu.toNat, hp⟩).toNat with hdv
  have hBm : (st.mem.get! (pu.toNat * 5 + d + 2098751)).toNat = B.toNat := by
    have := hlay.pos2card pu.toNat (d - 1) hp hb5
    simp only [u8, readLE_one, pos2cardAddr] at this
    rw [show pu.toNat * 5 + d + 2098751 = 2098752 + 5 * pu.toNat + (d - 1) by omega, this]
    rfl
  have hKm : (st.mem.get! (P + 28 + B.toNat / 16)).toNat = (p.kings.get ⟨B.toNat / 16, hs4⟩).toNat := by
    have := hpos.kings (B.toNat / 16) hs4
    simp only [u8, readLE_one] at this
    simpa [Vector.get] using this
  -- the head: the card, its suit, the comparison with the suit's king
  have hhead : ∀ rest r, Runs env rest ⟨st, (ls.set 1 (.i32 (BitVec.ofNat 32 B.toNat))).set 4
        (.i32 (BitVec.ofNat 32 (B.toNat / 16))),
        [.i32 (if B.toNat = (p.kings.get ⟨B.toNat / 16, hs4⟩).toNat then 1#32 else 0#32)]⟩ r →
      Runs env (gHead ++ rest) ⟨st, ls, []⟩ r := by
    intro rest r h
    have hmod : (pu.toNat * 5 + d + 2098751) % 4294967296 = pu.toNat * 5 + d + 2098751 := by omega
    have hmod2 : (P + 28 + B.toNat / 16) % 4294967296 = P + 28 + B.toNat / 16 := by omega
    simp only [gHead, List.cons_append, List.nil_append]
    kstep [hl12, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hl4, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen, hBm]
    kstep [hlen]
    kstep [hl19, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    rw [hKm]
    kstep [hlen]
    have hK := (p.kings.get ⟨B.toNat / 16, hs4⟩).toNat_lt
    have hB := B.toNat_lt
    generalize (p.kings.get ⟨B.toNat / 16, hs4⟩).toNat = K at h hK ⊢
    by_cases he : B.toNat = K
    · subst he
      simpa using h
    · have hne := ofNat32_ne (show B.toNat < 2 ^ 32 by omega) (show K < 2 ^ 32 by omega) he
      simpa [he, hne] using h
  have hsuit : (SUIT B).toNat = B.toNat / 16 := SUIT_toNat B
  by_cases hk : B.toNat = (p.kings.get ⟨B.toNat / 16, hs4⟩).toNat
  · -- the card is its suit's king: the king pile `10 + suit`
    have hkB : B = p.kings.get ⟨(SUIT B).toNat, hreal.1⟩ := by
      apply UInt8.toNat_inj.1
      rw [hk]; exact congrArg (fun x : UInt8 => x.toNat) (congrArg p.kings.get (Fin.ext hsuit.symm))
    have hgd : getDestination p pu g = .ok (10 + SUIT B) g := by
      have hidx : ((p.pileDepth[pu.toNat]'hp) - 1).toUInt32.toNat < 5 := by
        show ((p.pileDepth.get ⟨pu.toNat, hp⟩) - 1).toUInt32.toNat < 5
        rw [UInt8.toNat_toUInt32, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; show 1 ≤ _; omega)]
        exact hb5
      have hs32 : (SUIT B).toUInt32.toNat < 4 := by rw [UInt8.toNat_toUInt32]; exact hreal.1
      refine getDest_king p pu g B hp hidx ?_ hs32 ?_
      · show (g.pos2card.get ⟨pu.toNat, hp⟩).get ⟨_, hidx⟩ = B
        congr 1
        apply Fin.ext
        show ((p.pileDepth.get ⟨pu.toNat, hp⟩) - 1).toUInt32.toNat = d - 1
        rw [UInt8.toNat_toUInt32, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; show 1 ≤ _; omega)]
        rfl
      · rw [beq_iff_eq]
        conv_lhs => rw [hkB]
        rfl
    have hval : (10 + SUIT B).toNat = B.toNat / 16 + 10 := by
      rw [UInt8.toNat_add, hsuit, show (10 : UInt8).toNat = 10 from rfl]; omega
    refine ⟨_, (ls.set 1 (.i32 (BitVec.ofNat 32 B.toNat))).set 4 (.i32 (BitVec.ofNat 32 (B.toNat / 16))),
      hgd, ?_, by simp [hlen], fun k h1 h3 h4 => by simp [List.getElem?_set, Ne.symm h1, Ne.symm h4]⟩
    apply Runs.block_head (np := 0) (nr := 1) (by rfl) (sig := .br 0)
      (c1 := ⟨st, (ls.set 1 (.i32 (BitVec.ofNat 32 B.toNat))).set 4 (.i32 (BitVec.ofNat 32 (B.toNat / 16))),
        [.i32 (BitVec.ofNat 32 (10 + SUIT B).toNat)]⟩)
    · rw [pDestBody_eq, List.append_assoc, List.append_assoc]
      apply hhead
      apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl) (by rw [if_pos hk]) (by decide)
        (sig := .br 1)
      · simp only [gKing]
        kstep [hlen]
        kstep [hlen]
        kstep [hlen]
        rw [← hval]
        exact Runs.br_head _
      · rfl
    · simp only [afterBlock, List.take, List.drop_zero, List.append_nil]
      exact Runs.nil _
  · -- not the king: the walk
    rcases hspec with ⟨hk1, -⟩ | ⟨n, hn1, hn13, hfr, hnf, hgd⟩
    · have h1 := congrArg UInt8.toNat hk1
      have h2 : p.kings.get ⟨(SUIT B).toNat, (hwf.pos2card_real ⟨pu.toNat, hp⟩ ⟨_, hb5⟩).1⟩ =
          p.kings.get ⟨B.toNat / 16, hs4⟩ := congrArg p.kings.get (Fin.ext hsuit)
      exact absurd (h1.trans (congrArg UInt8.toNat h2)) hk
    have hVB : (VALUE B).toNat = B.toNat % 16 := VALUE_toNat B
    rw [hVB] at hn13
    have hv1 := hreal.2.1
    rw [hVB] at hv1
    have hBn : B.toNat + n < 64 := by
      have h1 := hreal.1; rw [hsuit] at h1
      omega
    have hcard : ∀ j, j ≤ n → (B + UInt8.ofNat j).toNat = B.toNat + j := fun j hj => by
      rw [UInt8.toNat_add, UInt8.toNat_ofNat']; omega
    have hc2p : ∀ j, j ≤ n → (st.mem.get! (B.toNat + j + 2098624)).toNat = (cardPile g (B + UInt8.ofNat j)).toNat :=
      fun j hj => by
        have := hlay.card2pile (B.toNat + j) (by omega)
        simp only [u8, readLE_one, card2pileAddr] at this
        rw [Nat.add_comm _ 2098624, this, cardPile, dif_pos (by rw [hcard j hj]; omega)]
        simp [Vector.get, hcard j hj]
    have hc2d : ∀ j, j ≤ n → (st.mem.get! (B.toNat + j + 2098688)).toNat = (cardDepth g (B + UInt8.ofNat j)).toNat :=
      fun j hj => by
        have := hlay.card2depth (B.toNat + j) (by omega)
        simp only [u8, readLE_one, card2depthAddr] at this
        rw [Nat.add_comm _ 2098688, this, cardDepth, dif_pos (by rw [hcard j hj]; omega)]
        simp [Vector.get, hcard j hj]
    have htp : ∀ j, j ≤ n → (st.mem.get! (B.toNat + j + 2098624)).toNat < 10 := fun j hj => by
      rw [hc2p j hj]
      exact hwf.pile_lt _ ⟨by rw [SUIT_toNat, hcard j hj]; have := hreal.1; rw [SUIT_toNat] at this; omega,
        by rw [VALUE_toNat, hcard j hj]; omega, by rw [VALUE_toNat, hcard j hj]; omega⟩
    have hD : ∀ j (hj : j ≤ n), (st.mem.get! (P + 4 + (st.mem.get! (B.toNat + j + 2098624)).toNat)).toNat =
        (p.pileDepth.get ⟨(cardPile g (B + UInt8.ofNat j)).toNat, by rw [← hc2p j hj]; exact htp j hj⟩).toNat :=
      fun j hj => by
        have := hpos.pileDepth _ (htp j hj)
        simp only [u8, readLE_one] at this
        rw [this]
        simp [Vector.get, hc2p j hj]
    have hfreeW : ∀ j, j ≤ n → (FreeW st.mem P (B.toNat + j) ↔ isFreeCard g p (B + UInt8.ofNat j)) :=
      fun j hj => by
        have hp10 : (cardPile g (B + UInt8.ofNat j)).toNat < 10 := by rw [← hc2p j hj]; exact htp j hj
        unfold FreeW isFreeCard
        rw [hD j hj, hc2d j hj]
        simp only [cardPile, cardDepth] at hp10 ⊢
        have h64 : (B + UInt8.ofNat j).toNat < 64 := by rw [hcard j hj]; omega
        simp only [dif_pos h64] at hp10 ⊢
        rw [dif_pos hp10]
    -- the loop
    obtain ⟨ls1, R1, hl1len, hl13, hl14, hl1k⟩ := gwalk_loop env
      { st with } P B.toNat n hP hbig hsz hBn htp
      (fun j h1 h2 => (hfreeW j (by omega)).2 (hfr j h1 h2)) (fun h => hnf ((hfreeW n le_rfl).1 h))
      n 0 ((ls.set 1 (.i32 (BitVec.ofNat 32 B.toNat))).set 4 (.i32 (BitVec.ofNat 32 (B.toNat / 16))))
      (by omega) (by omega) (by simp [hlen]) (by simp [hlen]) (by simp [List.getElem?_set, hl27])
    have hp10 : (cardPile g (B + UInt8.ofNat n)).toNat < 10 := by rw [← hc2p n le_rfl]; exact htp n le_rfl
    have hval : (if (pftVal g p (B + UInt8.ofNat n) == 1) = true then cardPile g (B + UInt8.ofNat n) else 14).toNat =
        if (st.mem.get! (P + 4 + (st.mem.get! (B.toNat + n + 2098624)).toNat)).toNat =
          (st.mem.get! (B.toNat + n + 2098688)).toNat + 1 then (st.mem.get! (B.toNat + n + 2098624)).toNat else 14 := by
      have hD' : (st.mem.get! (P + 4 + (cardPile g (B + UInt8.ofNat n)).toNat)).toNat =
          (p.pileDepth.get ⟨(cardPile g (B + UInt8.ofNat n)).toNat, hp10⟩).toNat := by
        have := hD n le_rfl
        simp only [hc2p n le_rfl] at this
        exact this
      rw [pftVal_eq g p _ hp10]
      simp only [hc2d n le_rfl, hc2p n le_rfl, hD']
      by_cases h1 : (p.pileDepth.get ⟨(cardPile g (B + UInt8.ofNat n)).toNat, hp10⟩).toNat =
          (cardDepth g (B + UInt8.ofNat n)).toNat + 1
      · rw [if_pos ((pftVal_one_iff _ _).2 h1), if_pos h1]
      · rw [if_neg (fun h => h1 ((pftVal_one_iff _ _).1 h)), if_neg h1]; rfl
    refine ⟨_, ls1, hgd, ?_, hl1len, ?_⟩
    · apply Runs.block_head (np := 0) (nr := 1) (by rfl) (sig := .normal)
        (c1 := ⟨st, ls1, [.i32 (BitVec.ofNat 32 (if (pftVal g p (B + UInt8.ofNat n) == 1) = true
          then cardPile g (B + UInt8.ofNat n) else 14).toNat)]⟩)
      · rw [pDestBody_eq, List.append_assoc, List.append_assoc]
        apply hhead
        apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp [hk]) (Runs.nil _)
        simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
        refine Runs.append (is₁ := [.loop .empty gWalk]) R1 ?_
        simp only [gTail]
        kstep [hl1len]
        kstep [hl1len, hl13]
        kstep [hl1len, hl14]
        kstep [hl1len]
        have hDl := (st.mem.get! (P + 4 + (st.mem.get! (B.toNat + n + 2098624)).toNat)).toNat_lt
        have hcl := (st.mem.get! (B.toNat + n + 2098688)).toNat_lt
        by_cases h1 : (st.mem.get! (P + 4 + (st.mem.get! (B.toNat + n + 2098624)).toNat)).toNat =
            (st.mem.get! (B.toNat + n + 2098688)).toNat + 1
        · have hpft := (pft_one_iff _ _ hDl hcl).2 h1
          rw [if_pos h1] at hval
          kstep [hl1len, hpft]
          kstep [hl1len]
          rw [hval]
          exact Runs.nil _
        · have hpft : ¬ (BitVec.ofNat 32 (st.mem.get! (P + 4 + (st.mem.get! (B.toNat + n + 2098624)).toNat)).toNat -
              BitVec.ofNat 32 (st.mem.get! (B.toNat + n + 2098688)).toNat = 1#32) :=
            fun h => h1 ((pft_one_iff _ _ hDl hcl).1 h)
          rw [if_neg h1] at hval
          kstep [hl1len, hpft, bne_iff_ne, ne_eq, not_false_eq_true]
          kstep [hl1len]
          rw [hval]
          exact Runs.nil _
      · simp only [afterBlock]
        exact Runs.nil _
    · intro k h1 h3 h4
      rw [hl1k k h1 h3 h4]
      simp [List.getElem?_set, Ne.symm h1, Ne.symm h4]

end Wasm.Func6Dest
