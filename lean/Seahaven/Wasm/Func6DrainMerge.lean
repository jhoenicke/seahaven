import Seahaven.Wasm.DrainLoop
import Seahaven.Wasm.Func6DrainCode

/-!
# Func 6 drain: the loops of the inlined `cleanupPile` copy

Func 6's drain is func 8's compiled code with other locals.  The statements keep func 8's
frame `F` (the child struct is at `F + 12`, func 6's local 2 holds `F + 12`), so all
addresses and struct offsets stay those of the func 8 proofs (`DrainMerge`).

`DL6` is the layout of func 6's 35 locals during the drain: the locals the drain never
writes are `X k`, the fixed addresses are those of func 8's `DL`, and the 17 written ones are
parameters, named by their func 6 index.  Func 8's local `l` lives in func 6's local:
1 ↦ 4, 5 ↦ 6, 6 ↦ 7, 8 ↦ 3, 10 ↦ 11, 11 ↦ 10, 14 ↦ 18, 16 ↦ 21, 17 ↦ 22, 18 ↦ 23,
19 ↦ 24, 20 ↦ 25, 25 ↦ 14; func 8's locals 3, 7, 9 and 12 hold several values that func 6
spreads over its locals 1, 5, 8 and 13.
-/

namespace Wasm.Func6Drain

open Wasm SolverLayout Func6DrainCode CleanupSim DrainMerge

set_option linter.unusedSimpArgs false

/-- Func 6's locals during the drain (func 8's frame `F`; `s` the drain's suit). -/
def DL6 (X : Nat → Val) (F s : Nat)
    (m1 m3 m4 m5 m6 m7 m8 m10 m11 m13 m14 m18 m21 m22 m23 m24 m25 : Val) : List Val :=
  [X 0, m1, .i32 (BitVec.ofNat 32 (F + 12)), m3, m4, m5, m6, m7, m8, X 9, m10, m11, X 12, m13, m14,
   X 15, X 16, .i32 (BitVec.ofNat 32 (F + 16)), m18, X 19, .i32 (BitVec.ofNat 32 (F + 26)), m21, m22,
   m23, m24, m25, X 26, X 27, .i32 (BitVec.ofNat 32 (F + 40)), .i32 (BitVec.ofNat 32 (F + 36)),
   .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (F + 36 + s)), X 32, X 33, X 34]

theorem DL6_length (X : Nat → Val) (F s : Nat)
    (m1 m3 m4 m5 m6 m7 m8 m10 m11 m13 m14 m18 m21 m22 m23 m24 m25 : Val) :
    (DL6 X F s m1 m3 m4 m5 m6 m7 m8 m10 m11 m13 m14 m18 m21 m22 m23 m24 m25).length = 35 := rfl

/-- Struct offsets from local 2 (`F + 12`). -/
theorem a44 (F : Nat) : F + 12 + 32 = F + 44 := by omega
theorem a45 (F : Nat) : F + 12 + 33 = F + 45 := by omega
theorem a46 (F : Nat) : F + 12 + 34 = F + 46 := by omega

/-! ## The merge loop -/

theorem dmerge_loop6 {σ} (env : Env σ) (st : Store σ) (X : Nat → Val) (F s d B base m : Nat)
    (hR ph : BitVec 32) (x3 x7 x10 x18 x21 x22 x23 x24 : Val)
    (hbase : 2 ≤ base) (hsz : base + 5 ≤ st.mem.size) (hsz2 : st.mem.size < 2 ^ 32)
    (hd5 : d ≤ 5) (hb : B < 64) (hm1 : 1 ≤ m) (hm : m < d)
    (hg : ∀ i, i < m → (st.mem.get! (base + (d - i) - 2)).toNat = B + i + 1)
    (hx : 1 < d - m → (st.mem.get! (base + (d - m) - 2)).toNat ≠ B + m + 1) :
    ∀ n i, m - i = n → 1 ≤ i → i ≤ m → i + 1 < d → ∀ (y13 : Val),
      ∃ y1' y13', RunsI env (.loop .empty mergeLoop6)
        ⟨st, DL6 X F s (.i32 (BitVec.ofNat 32 (d - i + 1))) x3 (.i32 (iterSub hR ph (i - 1)))
          (.i32 (BitVec.ofNat 32 (B + i))) (.i32 (BitVec.ofNat 32 d)) x7
          (.i32 (BitVec.ofNat 32 (i + 1))) x10 (.i32 (BitVec.ofNat 32 1)) y13
          (.i32 (BitVec.ofNat 32 base)) x18 x21 x22 x23 x24 (.i32 ph), []⟩
        (if 1 < d - m then .br 0 else .normal,
         ⟨st, DL6 X F s y1' x3 (.i32 (iterSub hR ph (if 1 < d - m then m else m - 1)))
          (.i32 (BitVec.ofNat 32 (B + m))) (.i32 (BitVec.ofNat 32 (m + 1))) x7
          (.i32 (BitVec.ofNat 32 (m + 1))) x10 (.i32 (BitVec.ofNat 32 (d - m))) y13'
          (.i32 (BitVec.ofNat 32 base)) x18 x21 x22 x23 x24 (.i32 ph), []⟩) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi1 him hid y13
    obtain rfl : i = m := by omega
    have hne := hx (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine ⟨.i32 (BitVec.ofNat 32 (d - (j + 1))),
      .i32 (BitVec.ofNat 32 (st.mem.get! (base + (d - (j + 1)) - 2)).toNat), ?_⟩
    simp only [show 1 < d - (j + 1) by omega, if_true, Nat.add_sub_cancel]
    refine RunsI.of_eq (RunsI.loop_out (c1 := ?c1) (k := 0) (np := 0) (nr := 0) (by rfl) ?body) ?eq
    case body =>
      simp only [mergeLoop6, DL6]
      iterate 17 wstep
      simp only [show d - (j + 1) + 1 - 1 = d - (j + 1) by omega]
      wstep
      simp only [hne, ne_eq, not_false_eq_true, decide_true, if_true]
      refine Runs.if_head_then (sig := ?sg) (c1 := ?cc) (np := 0) (nr := 0) (by rfl) rfl
        (by decide) ?thn ?aft
      case thn =>
        iterate 4 wstep
        exact Runs.br_head _
      case aft => rfl
    case eq => rfl
  | succ n ih =>
    intro i hn hi1 him hid y13
    have him' : i < m := by omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hrd : (st.mem.get! (base + (d - (j + 1)) - 2)).toNat = B + (j + 1) + 1 := hg _ him'
    have hbody : ∀ (r : Signal × Cfg σ), Runs env [.br_if 0]
        ⟨st, DL6 X F s (.i32 (BitVec.ofNat 32 (d - (j + 1)))) x3 (.i32 (iterSub hR ph (j + 1)))
          (.i32 (BitVec.ofNat 32 (B + (j + 1) + 1))) (.i32 (BitVec.ofNat 32 d)) x7
          (.i32 (BitVec.ofNat 32 (j + 1 + 1 + 1))) x10 (.i32 (BitVec.ofNat 32 1))
          (.i32 (BitVec.ofNat 32 (B + (j + 1) + 1))) (.i32 (BitVec.ofNat 32 base)) x18 x21 x22 x23 x24
          (.i32 ph),
         [.i32 (if decide (j + 1 + 1 + 1 ≠ d) = true then 1 else 0)]⟩ r →
        Runs env mergeLoop6
          ⟨st, DL6 X F s (.i32 (BitVec.ofNat 32 (d - (j + 1) + 1))) x3 (.i32 (iterSub hR ph j))
          (.i32 (BitVec.ofNat 32 (B + (j + 1)))) (.i32 (BitVec.ofNat 32 d)) x7
          (.i32 (BitVec.ofNat 32 (j + 1 + 1))) x10 (.i32 (BitVec.ofNat 32 1)) y13
          (.i32 (BitVec.ofNat 32 base)) x18 x21 x22 x23 x24 (.i32 ph), []⟩ r := by
      intro r hr
      simp only [mergeLoop6, DL6] at hr ⊢
      iterate 17 wstep
      simp only [show d - (j + 1) + 1 - 1 = d - (j + 1) by omega]
      wstep
      simp only [hrd, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      refine Runs.if_head_else (sig := .normal) (c1 := ?cc2) (np := 0) (nr := 0) (by rfl) rfl
        ?nb ?aft
      case nb => exact Runs.nil _
      simp only [afterBlock]
      iterate 8 wstep
      exact hr
    by_cases hlast : j + 1 + 1 + 1 = d
    · obtain rfl : m = j + 1 + 1 := by omega
      refine ⟨.i32 (BitVec.ofNat 32 (d - (j + 1))), .i32 (BitVec.ofNat 32 (B + (j + 1) + 1)), ?_⟩
      simp only [Nat.add_sub_cancel]
      refine RunsI.of_eq (RunsI.loop_exit (np := 0) (nr := 0) (by rfl)
        (hbody _ (Runs.br_if_not (s := []) (by simp [hlast]) (Runs.nil _)))) ?_
      subst hlast
      simp only [show ¬ 1 < j + 1 + 1 + 1 - (j + 1 + 1) by omega, if_false,
        show j + 1 + 1 + 1 - (j + 1 + 1) = 1 by omega, Nat.add_sub_cancel,
        show B + (j + 1) + 1 = B + (j + 1 + 1) by omega]
      rfl
    · obtain ⟨y1', y13', hr⟩ := ih (j + 1 + 1) (by omega) (by omega) (by omega) (by omega)
        (.i32 (BitVec.ofNat 32 (B + (j + 1) + 1)))
      refine ⟨y1', y13', ?_⟩
      simp only [Nat.add_sub_cancel] at hr ⊢
      rw [show d - (j + 1 + 1) + 1 = d - (j + 1) by omega,
        show B + (j + 1 + 1) = B + (j + 1) + 1 by omega] at hr
      exact RunsI.loop_again (np := 0) (nr := 0) (by rfl)
        (hbody _ (Runs.br_if_taken (v := 1) (s := []) (by simp [hlast]) (by decide))) hr

/-- **The merge block** (func 6's `dmerge_blk`).  Entry right after `mergeSetup6`: hash
after `removeFlute` `h - ph` in local 4, depth `d` in locals 1 and 13, the old hash `h` in
local 7, `base + d` in local 5, `1` in local 11, the top card `B` in local 10.  Exit: hash
`iterSub (h - ph) ph m` in local 4, flute `1 + m` in local 6, card `B + m` in local 5, depth
`d - m` in local 11. -/
theorem dmerge_blk6 {σ} (env : Env σ) (st : Store σ) (X : Nat → Val) (F s d B base m : Nat)
    (h ph : BitVec 32) (x3 x8 x18 x21 x22 x23 x24 y6 : Val)
    (hbase : 2 ≤ base) (hsz : base + 5 ≤ st.mem.size) (hsz2 : st.mem.size < 2 ^ 32)
    (hd1 : 1 ≤ d) (hd5 : d ≤ 5) (hb : B < 64) (hm : m < d)
    (hg : ∀ i, i < m → (st.mem.get! (base + (d - i) - 2)).toNat = B + i + 1)
    (hx : 1 < d - m → (st.mem.get! (base + (d - m) - 2)).toNat ≠ B + m + 1) :
    ∃ y1 y7 y8 y13, ∀ rest r, Runs env rest
        ⟨st, DL6 X F s y1 x3 (.i32 (iterSub (h - ph) ph m)) (.i32 (BitVec.ofNat 32 (B + m)))
          (.i32 (BitVec.ofNat 32 (1 + m))) y7 y8 (.i32 (BitVec.ofNat 32 B))
          (.i32 (BitVec.ofNat 32 (d - m))) y13 (.i32 (BitVec.ofNat 32 base)) x18 x21 x22 x23 x24
          (.i32 ph), []⟩ r →
      Runs env (.block .empty mergeBlk6 :: rest)
        ⟨st, DL6 X F s (.i32 (BitVec.ofNat 32 d)) x3 (.i32 (h - ph)) (.i32 (BitVec.ofNat 32 (base + d)))
          y6 (.i32 h) x8 (.i32 (BitVec.ofNat 32 B)) (.i32 (BitVec.ofNat 32 1))
          (.i32 (BitVec.ofNat 32 d)) (.i32 (BitVec.ofNat 32 base)) x18 x21 x22 x23 x24 (.i32 ph),
          []⟩ r := by
  by_cases h1 : d = 1
  · -- depth 1: nothing to merge
    subst h1
    obtain rfl : m = 0 := by omega
    refine ⟨.i32 (BitVec.ofNat 32 1), .i32 h, x8, .i32 (BitVec.ofNat 32 1), fun rest r hr => ?_⟩
    refine Runs.block_head (sig := .br 0) (c1 := ?mb1) (np := 0) (nr := 0) (by rfl) ?b ?k
    case b =>
      simp only [mergeBlk6, mergeHead6, DL6, List.cons_append]
      iterate 3 wstep
      refine Runs.if_head_then (sig := ?sg) (c1 := ?cc) (np := 0) (nr := 0) (by rfl) rfl
        (by decide) ?thn ?aft
      case thn =>
        iterate 4 wstep
        exact Runs.br_head _
      case aft => rfl
    case k => exact hr
  by_cases hm0 : m = 0
  · -- the first merge fails
    subst hm0
    have hx' : (st.mem.get! (base + d - 2)).toNat ≠ B + 1 := by
      have := hx (by omega); simpa using this
    refine ⟨.i32 (BitVec.ofNat 32 d), .i32 h, x8, .i32 (BitVec.ofNat 32 d), fun rest r hr => ?_⟩
    refine Runs.block_head (sig := .br 0) (c1 := ?mb2) (np := 0) (nr := 0) (by rfl) ?b2 ?k2
    case b2 =>
      simp only [mergeBlk6, mergeHead6, DL6, List.cons_append]
      iterate 3 wstep
      simp only [h1, decide_false, Bool.false_eq_true, if_false]
      apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
      simp only [afterBlock]
      iterate 11 wstep
      simp only [hx', ne_eq, not_false_eq_true, decide_true, if_true]
      refine Runs.if_head_then (sig := ?sgB) (c1 := ?ccB) (np := 0) (nr := 0) (by rfl) rfl
        (by decide) ?thnB ?aftB
      case thnB =>
        iterate 4 wstep
        exact Runs.br_head _
      case aftB => rfl
    case k2 => exact hr
  have hg0 : (st.mem.get! (base + d - 2)).toNat = B + 1 := by
    have := hg 0 (by omega); simpa using this
  have hpre : ∀ r', Runs env [.if_ .empty [.local_get 7, .local_set 4, .br 1] [], .i32_const 2,
        .local_set 8, .loop .empty mergeLoop6, .local_get 7, .local_set 4]
      ⟨st, DL6 X F s (.i32 (BitVec.ofNat 32 d)) x3 (.i32 (h - ph)) (.i32 (BitVec.ofNat 32 (B + 1)))
          (.i32 (BitVec.ofNat 32 d)) (.i32 (h - ph * BitVec.ofNat 32 d)) x8
          (.i32 (BitVec.ofNat 32 B)) (.i32 (BitVec.ofNat 32 (2 - 1))) (.i32 (BitVec.ofNat 32 d))
          (.i32 (BitVec.ofNat 32 base)) x18 x21 x22 x23 x24 (.i32 ph),
        [.i32 (if decide (d < 3) = true then 1 else 0)]⟩ r' →
      Runs env mergeBlk6
        ⟨st, DL6 X F s (.i32 (BitVec.ofNat 32 d)) x3 (.i32 (h - ph)) (.i32 (BitVec.ofNat 32 (base + d)))
          y6 (.i32 h) x8 (.i32 (BitVec.ofNat 32 B)) (.i32 (BitVec.ofNat 32 1))
          (.i32 (BitVec.ofNat 32 d)) (.i32 (BitVec.ofNat 32 base)) x18 x21 x22 x23 x24 (.i32 ph),
          []⟩ r' := by
    intro r' hr'
    simp only [mergeBlk6, mergeHead6, mergeRestPre6, mergeRestPost6, DL6, List.cons_append,
      List.nil_append, List.append_assoc] at hr' ⊢
    iterate 3 wstep
    simp only [h1, decide_false, Bool.false_eq_true, if_false]
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
    simp only [afterBlock]
    iterate 11 wstep
    simp only [hg0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
    simp only [afterBlock]
    iterate 6 wstep
    simp only [show 2 ≤ d by omega, decide_true, if_true]
    iterate 11 wstep
    have hsel : (if decide (d ≤ 2) = true then Val.i32 2#32 else Val.i32 (BitVec.ofNat 32 d)) =
        Val.i32 (BitVec.ofNat 32 d) := by
      by_cases h2 : d ≤ 2
      · rw [if_pos (by simpa using h2), show d = 2 by omega]
      · rw [if_neg (by simpa using h2)]
    simp only [hsel]
    iterate 9 wstep
    exact hr'
  by_cases h2 : d = 2
  · -- depth 2: the one merge empties the rest of the pile
    subst h2
    obtain rfl : m = 1 := by omega
    refine ⟨.i32 (BitVec.ofNat 32 2), .i32 (h - ph * BitVec.ofNat 32 2), x8, .i32 (BitVec.ofNat 32 2),
      fun rest r hr => ?_⟩
    rw [show iterSub (h - ph) ph 1 = h - ph * BitVec.ofNat 32 2 from (hash_full h ph 2 (by omega)).symm]
      at hr
    refine Runs.block_head (sig := .br 0) (c1 := ?mbC) (np := 0) (nr := 0) (by rfl) (hpre _ ?ifC) ?kC
    case ifC =>
      refine Runs.if_head_then (sig := ?sgC) (c1 := ?ccC) (np := 0) (nr := 0) (by rfl) rfl
        (by decide) ?thnC ?aftC
      case thnC =>
        simp only [DL6]
        iterate 2 wstep
        exact Runs.br_head _
      case aftC => rfl
    case kC => exact hr
  · -- depth at least 3: the loop
    obtain ⟨y1', y13', hloop⟩ := dmerge_loop6 env st X F s d B base m (h - ph) ph x3
      (.i32 (h - ph * BitVec.ofNat 32 d)) (.i32 (BitVec.ofNat 32 B)) x18 x21 x22 x23 x24
      hbase hsz hsz2 hd5 hb (by omega) hm hg hx (m - 1) 1 rfl (Nat.le_refl 1) (by omega) (by omega)
      (.i32 (BitVec.ofNat 32 d))
    rw [show d - 1 + 1 = d by omega] at hloop
    have hhead : ∀ r', Runs env (.loop .empty mergeLoop6 :: [.local_get 7, .local_set 4])
        ⟨st, DL6 X F s (.i32 (BitVec.ofNat 32 d)) x3 (.i32 (iterSub (h - ph) ph (1 - 1)))
          (.i32 (BitVec.ofNat 32 (B + 1))) (.i32 (BitVec.ofNat 32 d)) (.i32 (h - ph * BitVec.ofNat 32 d))
          (.i32 (BitVec.ofNat 32 (1 + 1))) (.i32 (BitVec.ofNat 32 B)) (.i32 (BitVec.ofNat 32 1))
          (.i32 (BitVec.ofNat 32 d)) (.i32 (BitVec.ofNat 32 base)) x18 x21 x22 x23 x24 (.i32 ph),
          []⟩ r' →
        Runs env mergeBlk6
        ⟨st, DL6 X F s (.i32 (BitVec.ofNat 32 d)) x3 (.i32 (h - ph)) (.i32 (BitVec.ofNat 32 (base + d)))
          y6 (.i32 h) x8 (.i32 (BitVec.ofNat 32 B)) (.i32 (BitVec.ofNat 32 1))
          (.i32 (BitVec.ofNat 32 d)) (.i32 (BitVec.ofNat 32 base)) x18 x21 x22 x23 x24 (.i32 ph),
          []⟩ r' := by
      intro r' hr'
      apply hpre
      simp only [show ¬ d < 3 by omega, decide_false, Bool.false_eq_true, if_false]
      apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
      simp only [afterBlock, DL6] at hr' ⊢
      iterate 2 wstep
      exact hr'
    by_cases hlast : 1 < d - m
    · simp only [hlast, if_true] at hloop
      refine ⟨y1', .i32 (h - ph * BitVec.ofNat 32 d), .i32 (BitVec.ofNat 32 (m + 1)), y13',
        fun rest r hr => ?_⟩
      rw [Nat.add_comm 1 m] at hr
      exact Runs.block_head (np := 0) (nr := 0) (by rfl) (hhead _ (Runs.cons_abrupt hloop (by simp))) hr
    · simp only [hlast, if_false] at hloop
      obtain rfl : m = d - 1 := by omega
      refine ⟨y1', .i32 (h - ph * BitVec.ofNat 32 d), .i32 (BitVec.ofNat 32 (d - 1 + 1)), y13',
        fun rest r hr => ?_⟩
      rw [← hash_full h ph d hd1, Nat.add_comm 1 (d - 1)] at hr
      refine Runs.block_head (sig := .normal) (c1 := ?mbD) (np := 0) (nr := 0) (by rfl)
        (hhead _ (Runs.cons hloop ?tlD)) ?kD
      case tlD =>
        simp only [DL6]
        wstep; wstep
        exact Runs.nil _
      case kD => exact hr

/-! ## The freed loop -/

/-- Freed-loop iteration `j` (func 6's `dfreed_loop`): `usedSpace` (also kept, as a 32-bit
value `w`, in local 8) one lower per freed card; the card in local 1, the flute in local 6,
`&aces[s]` in local 10 (`s` the suit of the cleanup, `sd` the drain's). -/
theorem dfreed_loop6 {σ} (env : Env σ) (st : Store σ) (X : Nat → Val) (F s sd pc0 a0 fl0 f : Nat)
    (u0 : UInt8) (M0 : ByteArray) (x3 x4 x5 x11 x13 x14 x18 x21 x22 x23 x24 x25 : Val)
    (hF : 2098752 ≤ F) (hsz : F + 48 ≤ M0.size) (hsz2 : M0.size < 2 ^ 32) (hs : s < 4)
    (hpc : pc0 < 64) (hfl : fl0 + f < 256) (hf : f ≤ pc0)
    (hcp : ∀ x, x < 64 → (M0.get! (x + 2098624)).toNat < 10)
    (haces : (M0.get! (F + 36 + s)).toNat = a0)
    (hG : ∀ j, j < f → a0 < pc0 - j ∧
      (M0.get! (F + 16 + (M0.get! (pc0 - j + 2098624)).toNat)).toNat ≤
        (M0.get! (pc0 - j + 2098688)).toNat)
    (hx : ¬ (a0 < pc0 - f ∧
      (M0.get! (F + 16 + (M0.get! (pc0 - f + 2098624)).toNat)).toNat ≤
        (M0.get! (pc0 - f + 2098688)).toNat)) :
    ∀ n j, f - j = n + 1 → ∀ (Mj : ByteArray) (w : BitVec 32) (y7 : Val),
      Mj.size = M0.size → (∀ a, a ≠ F + 44 → Mj.get! a = M0.get! a) →
      Mj.get! (F + 44) = u0 - UInt8.ofNat j → UInt8.ofNat w.toNat = u0 - UInt8.ofNat j →
      ∃ sig Mf y8, Mf.size = M0.size ∧ (∀ a, a ≠ F + 44 → Mf.get! a = M0.get! a) ∧
        Mf.get! (F + 44) = u0 - UInt8.ofNat f ∧ (sig = .normal ∨ sig = .br 0) ∧
        RunsI env (.loop .empty freedLoop6)
          ⟨{ st with mem := Mj }, DL6 X F sd (.i32 (BitVec.ofNat 32 (pc0 - j))) x3 x4 x5
            (.i32 (BitVec.ofNat 32 (fl0 + j))) y7 (.i32 w) (.i32 (BitVec.ofNat 32 (F + 36 + s))) x11
            x13 x14 x18 x21 x22 x23 x24 x25, []⟩
          (sig, ⟨{ st with mem := Mf }, DL6 X F sd (.i32 (BitVec.ofNat 32 (pc0 - f))) x3 x4 x5
            (.i32 (BitVec.ofNat 32 (fl0 + f))) (.i32 (BitVec.ofNat 32 a0)) y8
            (.i32 (BitVec.ofNat 32 (F + 36 + s))) x11 x13 x14 x18 x21 x22 x23 x24 x25, []⟩) := by
  have ha0 : a0 < 256 := haces ▸ (M0.get! (F + 36 + s)).toNat_lt
  intro n
  induction n with
  | zero =>
    intro j hn Mj w y7 hMs hMf hMu hw
    have hj : j + 1 = f := by omega
    subst hj
    have hun : u0 - UInt8.ofNat j - 1 = u0 - UInt8.ofNat (j + 1) := by
      rw [UInt8.sub_sub, UInt8.ofNat_add]; rfl
    simp only [freedLoop6, DL6]
    by_cases hA : pc0 - j - 1 ≤ a0
    · refine ⟨.br 0, Mj.set! (F + 44) (u0 - UInt8.ofNat (j + 1)), .i32 (w - 1#32), by simp [hMs],
        fun a ha => by rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha), hMf a ha],
        by rw [ByteArray.get!_set!_same _ _ _ (by omega)], Or.inr rfl, ?_⟩
      refine RunsI.of_eq (RunsI.loop_out (c1 := ?c1) (k := 0) (np := 0) (nr := 0) (by rfl) ?body) ?eq
      case body =>
        iterate 6 wstep [a44]
        rw [u8_bv_sub_one, hw, hun]
        iterate 10 wstep
        rw [hMf (F + 36 + s) (by omega), haces]
        wstep; wstep
        simp only [hA, decide_true, if_true]
        refine Runs.br_if_taken (v := 1) (s := []) ?_ (by decide)
        rfl
      case eq =>
        simp only [show pc0 - j - 1 = pc0 - (j + 1) by omega,
          show fl0 + j + 1 = fl0 + (j + 1) by omega]
        rfl
    · have hB := hx
      simp only [show a0 < pc0 - (j + 1) by omega, true_and, Nat.not_le] at hB
      refine ⟨.normal, Mj.set! (F + 44) (u0 - UInt8.ofNat (j + 1)), .i32 (w - 1#32), by simp [hMs],
        fun a ha => by rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha), hMf a ha],
        by rw [ByteArray.get!_set!_same _ _ _ (by omega)], Or.inl rfl, ?_⟩
      refine RunsI.of_eq (RunsI.loop_exit (c1 := ?c1') (np := 0) (nr := 0) (by rfl) ?body') ?eq'
      case body' =>
        iterate 6 wstep [a44]
        rw [u8_bv_sub_one, hw, hun]
        iterate 10 wstep
        rw [hMf (F + 36 + s) (by omega), haces]
        wstep; wstep
        simp only [show ¬ pc0 - j - 1 ≤ a0 by omega, decide_false, Bool.false_eq_true, if_false]
        refine Runs.br_if_not (s := []) ?hs0 ?_
        case hs0 => rfl
        iterate 5 wstep
        rw [hMf (pc0 - j - 1 + 2098624) (by omega), hMf (pc0 - j - 1 + 2098688) (by omega)]
        have hcpb := hcp (pc0 - j - 1) (by omega)
        have hB' := hB
        rw [show pc0 - (j + 1) = pc0 - j - 1 by omega] at hB'
        generalize (M0.get! (pc0 - j - 1 + 2098624)).toNat = xv at hcpb hB' ⊢
        have hyv := (M0.get! (pc0 - j - 1 + 2098688)).toNat_lt
        generalize (M0.get! (pc0 - j - 1 + 2098688)).toNat = yv at hB' hyv ⊢
        iterate 2 wstep
        rw [hMf (F + 16 + xv) (by omega)]
        have hzv := (M0.get! (F + 16 + xv)).toNat_lt
        generalize (M0.get! (F + 16 + xv)).toNat = zv at hB' hzv ⊢
        wstep
        simp only [show ¬ zv ≤ yv by omega, decide_false, Bool.false_eq_true, if_false]
        refine Runs.br_if_not (s := []) ?hs1 ?nil
        case hs1 => rfl
        case nil => exact Runs.nil _
      case eq' =>
        simp only [show pc0 - j - 1 = pc0 - (j + 1) by omega,
          show fl0 + j + 1 = fl0 + (j + 1) by omega]
        rfl
  | succ n ih =>
    intro j hn Mj w y7 hMs hMf hMu hw
    have hgj1 := hG (j + 1) (by omega)
    have hgj := hG j (by omega)
    have hun : u0 - UInt8.ofNat j - 1 = u0 - UInt8.ofNat (j + 1) := by
      rw [UInt8.sub_sub, UInt8.ofNat_add]; rfl
    have hbody : Runs env freedLoop6
        ⟨{ st with mem := Mj }, DL6 X F sd (.i32 (BitVec.ofNat 32 (pc0 - j))) x3 x4 x5
          (.i32 (BitVec.ofNat 32 (fl0 + j))) y7 (.i32 w) (.i32 (BitVec.ofNat 32 (F + 36 + s))) x11
          x13 x14 x18 x21 x22 x23 x24 x25, []⟩
        (.br 0, ⟨{ st with mem := Mj.set! (F + 44) (u0 - UInt8.ofNat (j + 1)) },
          DL6 X F sd (.i32 (BitVec.ofNat 32 (pc0 - j - 1))) x3 x4 x5
          (.i32 (BitVec.ofNat 32 (fl0 + j + 1))) (.i32 (BitVec.ofNat 32 a0)) (.i32 (w - 1#32))
          (.i32 (BitVec.ofNat 32 (F + 36 + s))) x11 x13 x14 x18 x21 x22 x23 x24 x25, []⟩) := by
      simp only [freedLoop6, DL6]
      iterate 6 wstep [a44]
      rw [u8_bv_sub_one, hw, hun]
      iterate 10 wstep
      rw [hMf (F + 36 + s) (by omega), haces]
      wstep; wstep
      simp only [show ¬ pc0 - j - 1 ≤ a0 by omega, decide_false, Bool.false_eq_true, if_false]
      refine Runs.br_if_not (s := []) ?hs0 ?_
      case hs0 => rfl
      iterate 5 wstep
      have hcpb : (M0.get! (pc0 - j - 1 + 2098624)).toNat < 10 := hcp _ (by omega)
      have hG' : (M0.get! (F + 16 + (M0.get! (pc0 - j - 1 + 2098624)).toNat)).toNat ≤
          (M0.get! (pc0 - j - 1 + 2098688)).toNat := by
        rw [show pc0 - j - 1 = pc0 - (j + 1) by omega]; exact hgj1.2
      rw [hMf (pc0 - j - 1 + 2098624) (by omega), hMf (pc0 - j - 1 + 2098688) (by omega)]
      generalize (M0.get! (pc0 - j - 1 + 2098624)).toNat = xv at hcpb hG' ⊢
      have hyv := (M0.get! (pc0 - j - 1 + 2098688)).toNat_lt
      generalize (M0.get! (pc0 - j - 1 + 2098688)).toNat = yv at hG' hyv ⊢
      iterate 2 wstep
      rw [hMf (F + 16 + xv) (by omega)]
      have hzv := (M0.get! (F + 16 + xv)).toNat_lt
      generalize (M0.get! (F + 16 + xv)).toNat = zv at hG' hzv ⊢
      wstep
      simp only [hG', decide_true, if_true]
      refine Runs.br_if_taken (v := 1) (s := []) ?_ (by decide)
      rfl
    obtain ⟨sig, Mf, y8, hfs, hff, hfu, hsig, hr⟩ := ih (j + 1) (by omega)
      (Mj.set! (F + 44) (u0 - UInt8.ofNat (j + 1))) (w - 1#32) (.i32 (BitVec.ofNat 32 a0))
      (by simp [hMs])
      (fun a ha => by rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha), hMf a ha])
      (by rw [ByteArray.get!_set!_same _ _ _ (by omega)])
      (by rw [u8_bv_sub_one, hw, hun])
    refine ⟨sig, Mf, y8, hfs, hff, hfu, hsig, ?_⟩
    rw [show pc0 - (j + 1) = pc0 - j - 1 by omega, show fl0 + (j + 1) = fl0 + j + 1 by omega] at hr
    exact RunsI.loop_again (np := 0) (nr := 0) (by rfl) hbody hr

/-- **The freed block** (func 6's `dfreed_blk`).  Entry after the merge block: flute `fl0`
in local 6, the top card `B` in local 10, the suit `s` in local 18.  Func 6 adds
`s + (F + 36)` where func 8 adds `(F + 36) + s`. -/
theorem dfreed_blk6 {σ} (env : Env σ) (st : Store σ) (X : Nat → Val) (F s sd b0 a0 fl0 f : Nat)
    (u0 : UInt8) (x3 x4 x5 x11 x13 x14 x21 x22 x23 x24 x25 y1 y7 y8 : Val)
    (hF : 2098752 ≤ F) (hsz : F + 48 ≤ st.mem.size) (hsz2 : st.mem.size < 2 ^ 32) (hs : s < 4)
    (hb1 : 1 ≤ b0) (hb0 : b0 < 64) (hfl : fl0 + f < 256) (hf : f ≤ b0 - 1)
    (hcp : ∀ x, x < 64 → (st.mem.get! (x + 2098624)).toNat < 10)
    (haces : (st.mem.get! (F + 36 + s)).toNat = a0)
    (hu : st.mem.get! (F + 44) = u0)
    (hG : ∀ j, j < f → a0 < b0 - 1 - j ∧
      (st.mem.get! (F + 16 + (st.mem.get! (b0 - 1 - j + 2098624)).toNat)).toNat ≤
        (st.mem.get! (b0 - 1 - j + 2098688)).toNat)
    (hx : ¬ (a0 < b0 - 1 - f ∧
      (st.mem.get! (F + 16 + (st.mem.get! (b0 - 1 - f + 2098624)).toNat)).toNat ≤
        (st.mem.get! (b0 - 1 - f + 2098688)).toNat)) :
    ∃ Mf y8', Mf.size = st.mem.size ∧ (∀ a, a ≠ F + 44 → Mf.get! a = st.mem.get! a) ∧
      Mf.get! (F + 44) = u0 - UInt8.ofNat f ∧
      ∀ rest r, Runs env rest
          ⟨{ st with mem := Mf }, DL6 X F sd (.i32 (BitVec.ofNat 32 (b0 - 1 - f))) x3 x4 x5
            (.i32 (BitVec.ofNat 32 (fl0 + f))) (.i32 (BitVec.ofNat 32 a0)) y8'
            (.i32 (BitVec.ofNat 32 (F + 36 + s))) x11 x13 x14 (.i32 (BitVec.ofNat 32 s)) x21 x22 x23
            x24 x25, []⟩ r →
        Runs env (.block .empty freedBlk6 :: rest)
          ⟨st, DL6 X F sd y1 x3 x4 x5 (.i32 (BitVec.ofNat 32 fl0)) y7 y8 (.i32 (BitVec.ofNat 32 b0))
            x11 x13 x14 (.i32 (BitVec.ofNat 32 s)) x21 x22 x23 x24 x25, []⟩ r := by
  have ha0 : a0 < 256 := haces ▸ (st.mem.get! (F + 36 + s)).toNat_lt
  have hcomm : s + (F + 36) = F + 36 + s := by omega
  -- the entry: compute `prevCard`, load `aces[suit]`, first check
  have hentry : ∀ r', Runs env (.br_if 0 :: (freedBlk6.drop 12))
      ⟨st, DL6 X F sd (.i32 (BitVec.ofNat 32 (b0 - 1))) x3 x4 x5 (.i32 (BitVec.ofNat 32 fl0))
        (.i32 (BitVec.ofNat 32 a0)) y8 (.i32 (BitVec.ofNat 32 (F + 36 + s))) x11 x13 x14
        (.i32 (BitVec.ofNat 32 s)) x21 x22 x23 x24 x25,
        [.i32 (if decide (b0 - 1 ≤ a0) = true then 1 else 0)]⟩ r' →
      Runs env freedBlk6
        ⟨st, DL6 X F sd y1 x3 x4 x5 (.i32 (BitVec.ofNat 32 fl0)) y7 y8 (.i32 (BitVec.ofNat 32 b0))
          x11 x13 x14 (.i32 (BitVec.ofNat 32 s)) x21 x22 x23 x24 x25, []⟩ r' := by
    intro r' hr'
    simp only [freedBlk6, freedPre6, DL6, List.cons_append] at hr' ⊢
    iterate 9 wstep [hcomm]
    rw [haces]
    iterate 2 wstep
    exact hr'
  have hcp0 := hcp (b0 - 1) (by omega)
  -- the second check, after the first one passed
  have hsecond : a0 < b0 - 1 → ∀ r', Runs env (.br_if 0 :: (freedBlk6.drop 21))
      ⟨st, DL6 X F sd (.i32 (BitVec.ofNat 32 (b0 - 1))) x3 x4 x5 (.i32 (BitVec.ofNat 32 fl0))
        (.i32 (BitVec.ofNat 32 a0)) y8 (.i32 (BitVec.ofNat 32 (F + 36 + s))) x11 x13 x14
        (.i32 (BitVec.ofNat 32 s)) x21 x22 x23 x24 x25,
        [.i32 (if decide ((st.mem.get! (b0 - 1 + 2098688)).toNat <
            (st.mem.get! (F + 16 + (st.mem.get! (b0 - 1 + 2098624)).toNat)).toNat) = true
          then 1 else 0)]⟩ r' →
      Runs env freedBlk6
        ⟨st, DL6 X F sd y1 x3 x4 x5 (.i32 (BitVec.ofNat 32 fl0)) y7 y8 (.i32 (BitVec.ofNat 32 b0))
          x11 x13 x14 (.i32 (BitVec.ofNat 32 s)) x21 x22 x23 x24 x25, []⟩ r' := by
    intro hlt r' hr'
    apply hentry
    refine Runs.br_if_not (s := []) ?_ ?_
    · simp [show ¬ b0 - 1 ≤ a0 by omega]
    simp only [freedBlk6, freedPre6, DL6, List.drop, List.cons_append] at hr' ⊢
    iterate 8 wstep
    exact hr'
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨st.mem, y8, rfl, fun _ _ => rfl,
      by rw [hu, show UInt8.ofNat 0 = 0 from rfl, UInt8.sub_zero], fun rest r hr => ?_⟩
    simp only [Nat.sub_zero, Nat.add_zero] at hr hx
    by_cases ha : b0 - 1 ≤ a0
    · refine Runs.block_head (np := 0) (nr := 0) (by rfl)
        (hentry _ (Runs.br_if_taken (v := 1) (s := []) (by simp [ha]) (by decide))) ?_
      exact hr
    · have hlt : (st.mem.get! (b0 - 1 + 2098688)).toNat <
          (st.mem.get! (F + 16 + (st.mem.get! (b0 - 1 + 2098624)).toNat)).toNat := by
        have := hx; simp only [show a0 < b0 - 1 by omega, true_and, Nat.not_le] at this
        exact this
      refine Runs.block_head (np := 0) (nr := 0) (by rfl)
        (hsecond (by omega) _ (Runs.br_if_taken (v := 1) (s := []) (by simp [hlt]) (by decide))) ?_
      exact hr
  · have hg0 := hG 0 (by omega)
    simp only [Nat.sub_zero] at hg0
    obtain ⟨sig, Mf, y8', hfs, hff, hfu, hsig, hloop⟩ := dfreed_loop6 env st X F s sd (b0 - 1) a0 fl0
      f u0 st.mem x3 x4 x5 x11 x13 x14 (.i32 (BitVec.ofNat 32 s)) x21 x22 x23 x24 x25 hF hsz hsz2 hs
      (by omega) hfl hf hcp haces hG hx (f - 1) 0
      (by omega) st.mem (BitVec.ofNat 32 u0.toNat) (.i32 (BitVec.ofNat 32 a0)) rfl (fun _ _ => rfl)
      (by rw [hu, show UInt8.ofNat 0 = 0 from rfl, UInt8.sub_zero])
      (by rw [show UInt8.ofNat 0 = 0 from rfl, UInt8.sub_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := u0.toNat_lt; omega), UInt8.ofNat_toNat])
    refine ⟨Mf, y8', hfs, hff, hfu, fun rest r hr => ?_⟩
    rw [Nat.sub_zero, Nat.add_zero] at hloop
    have hrun : ∀ r', Runs env [.loop .empty freedLoop6]
        ⟨st, DL6 X F sd (.i32 (BitVec.ofNat 32 (b0 - 1))) x3 x4 x5 (.i32 (BitVec.ofNat 32 fl0))
          (.i32 (BitVec.ofNat 32 a0)) (.i32 (BitVec.ofNat 32 u0.toNat))
          (.i32 (BitVec.ofNat 32 (F + 36 + s))) x11 x13 x14 (.i32 (BitVec.ofNat 32 s)) x21 x22 x23
          x24 x25, []⟩ r' →
        Runs env freedBlk6
          ⟨st, DL6 X F sd y1 x3 x4 x5 (.i32 (BitVec.ofNat 32 fl0)) y7 y8 (.i32 (BitVec.ofNat 32 b0))
            x11 x13 x14 (.i32 (BitVec.ofNat 32 s)) x21 x22 x23 x24 x25, []⟩ r' := by
      intro r' hr'
      refine hsecond (by omega) _ (Runs.br_if_not (s := []) ?_ ?_)
      · simp [show ¬ (st.mem.get! (b0 - 1 + 2098688)).toNat <
          (st.mem.get! (F + 16 + (st.mem.get! (b0 - 1 + 2098624)).toNat)).toNat by omega]
      simp only [freedBlk6, freedPre6, DL6, List.drop, List.cons_append] at hr' ⊢
      iterate 3 wstep [a44]
      rw [hu]
      exact hr'
    rcases hsig with rfl | rfl
    · exact Runs.block_head (np := 0) (nr := 0) (by rfl) (hrun _ (Runs.cons hloop (Runs.nil _))) hr
    · exact Runs.block_head (np := 0) (nr := 0) (by rfl) (hrun _ (Runs.cons_abrupt hloop (by simp))) hr

end Wasm.Func6Drain
