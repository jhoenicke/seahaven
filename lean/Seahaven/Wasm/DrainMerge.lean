import Seahaven.Wasm.DrainCode
import Seahaven.Wasm.CleanupSim

/-!
# The loops of the inlined `cleanupPile` copy in function 8

Function 8's `moveAces` drain contains a second, inlined copy of
`SolverCleanupPile` (after `SolverRemoveFlute`), compiled differently from
function 2: the hash lives in a local, the first merge iteration is peeled and
the merge assumes the whole pile merges until shown otherwise, and `usedSpace`
is kept in a local in the freed loop.  This file runs its two loops
(`dmerge_blk`, `dfreed_blk`) against the guard facts of `merge_guards` /
`freed_guards`, as `merge_block`/`freed_block` do for function 2.
-/

namespace Wasm.DrainMerge

open Wasm SolverLayout SolverCode8 CleanupSim

set_option linter.unusedSimpArgs false

theorem iterSub_succ (h ph : BitVec 32) (i : Nat) : iterSub h ph (i + 1) = iterSub h ph i - ph := rfl

theorem iterSub_eq_mul (h ph : BitVec 32) : ∀ m, iterSub h ph m = h - ph * BitVec.ofNat 32 m
  | 0 => by simp [iterSub]
  | m + 1 => by
    rw [iterSub_succ, iterSub_eq_mul h ph m, BitVec.sub_sub, show BitVec.ofNat 32 (m + 1) =
      BitVec.ofNat 32 m + 1 by simp [BitVec.ofNat_add], BitVec.mul_add]
    simp

/-! ## The merge loop (iterations `2 …`, the first one peeled) -/

/-- Entry of merge iteration `i` (`1 ≤ i`, `i` merges done): hash `iterSub hR ph (i-1)`
in local 1 (it is decremented first), depth `d - i + 1` in local 3, the bound `d` in
local 5, the counter `i + 1` in local 7, the card `B + i` in local 9. -/
theorem dmerge_loop {σ} (env : Env σ) (st : Store σ) (d B base m : Nat) (hR ph : BitVec 32)
    (x0 x2 x4 x6 x8 x11 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 : Val)
    (hbase : 2 ≤ base) (hsz : base + 5 ≤ st.mem.size) (hsz2 : st.mem.size < 2 ^ 32)
    (hd5 : d ≤ 5) (hb : B < 64) (hm1 : 1 ≤ m) (hm : m < d)
    (hg : ∀ i, i < m → (st.mem.get! (base + (d - i) - 2)).toNat = B + i + 1)
    (hx : 1 < d - m → (st.mem.get! (base + (d - m) - 2)).toNat ≠ B + m + 1) :
    ∀ n i, m - i = n → 1 ≤ i → i ≤ m → i + 1 < d → ∀ (y12 : Val),
      ∃ y3' y12', RunsI env (.loop .empty mergeLoop)
        ⟨st, [x0, .i32 (iterSub hR ph (i - 1)), x2, .i32 (BitVec.ofNat 32 (d - i + 1)), x4,
          .i32 (BitVec.ofNat 32 d), x6, .i32 (BitVec.ofNat 32 (i + 1)), x8,
          .i32 (BitVec.ofNat 32 (B + i)), .i32 (BitVec.ofNat 32 1), x11, y12, x13, x14, x15, x16,
          x17, x18, x19, .i32 ph, x21, x22, x23, x24, .i32 (BitVec.ofNat 32 base)], []⟩
        (if 1 < d - m then .br 0 else .normal,
         ⟨st, [x0, .i32 (iterSub hR ph (if 1 < d - m then m else m - 1)), x2, y3', x4,
          .i32 (BitVec.ofNat 32 (m + 1)), x6, .i32 (BitVec.ofNat 32 (m + 1)), x8,
          .i32 (BitVec.ofNat 32 (B + m)), .i32 (BitVec.ofNat 32 (d - m)), x11, y12', x13, x14, x15,
          x16, x17, x18, x19, .i32 ph, x21, x22, x23, x24, .i32 (BitVec.ofNat 32 base)], []⟩) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi1 him hid y12
    obtain rfl : i = m := by omega
    have hne := hx (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine ⟨.i32 (BitVec.ofNat 32 (d - (j + 1))),
      .i32 (BitVec.ofNat 32 (st.mem.get! (base + (d - (j + 1)) - 2)).toNat), ?_⟩
    simp only [show 1 < d - (j + 1) by omega, if_true, Nat.add_sub_cancel]
    refine RunsI.of_eq (RunsI.loop_out (c1 := ?c1) (k := 0) (np := 0) (nr := 0) (by rfl) ?body) ?eq
    case body =>
      simp only [mergeLoop]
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
    intro i hn hi1 him hid y12
    have him' : i < m := by omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hrd : (st.mem.get! (base + (d - (j + 1)) - 2)).toNat = B + (j + 1) + 1 := hg _ him'
    have hbody : ∀ (r : Signal × Cfg σ), Runs env [.br_if 0]
        ⟨st, [x0, .i32 (iterSub hR ph (j + 1)), x2, .i32 (BitVec.ofNat 32 (d - (j + 1))), x4,
          .i32 (BitVec.ofNat 32 d), x6, .i32 (BitVec.ofNat 32 (j + 1 + 1 + 1)), x8,
          .i32 (BitVec.ofNat 32 (B + (j + 1) + 1)), .i32 (BitVec.ofNat 32 1), x11,
          .i32 (BitVec.ofNat 32 (B + (j + 1) + 1)), x13, x14, x15, x16,
          x17, x18, x19, .i32 ph, x21, x22, x23, x24, .i32 (BitVec.ofNat 32 base)],
         [.i32 (if decide (j + 1 + 1 + 1 ≠ d) = true then 1 else 0)]⟩ r →
        Runs env mergeLoop
          ⟨st, [x0, .i32 (iterSub hR ph j), x2, .i32 (BitVec.ofNat 32 (d - (j + 1) + 1)), x4,
          .i32 (BitVec.ofNat 32 d), x6, .i32 (BitVec.ofNat 32 (j + 1 + 1)), x8,
          .i32 (BitVec.ofNat 32 (B + (j + 1))), .i32 (BitVec.ofNat 32 1), x11, y12, x13, x14, x15, x16,
          x17, x18, x19, .i32 ph, x21, x22, x23, x24, .i32 (BitVec.ofNat 32 base)], []⟩ r := by
      intro r hr
      simp only [mergeLoop]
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
    · obtain ⟨y3', y12', hr⟩ := ih (j + 1 + 1) (by omega) (by omega) (by omega) (by omega)
        (.i32 (BitVec.ofNat 32 (B + (j + 1) + 1)))
      refine ⟨y3', y12', ?_⟩
      simp only [Nat.add_sub_cancel] at hr ⊢
      rw [show d - (j + 1 + 1) + 1 = d - (j + 1) by omega,
        show B + (j + 1 + 1) = B + (j + 1) + 1 by omega] at hr
      exact RunsI.loop_again (np := 0) (nr := 0) (by rfl)
        (hbody _ (Runs.br_if_taken (v := 1) (s := []) (by simp [hlast]) (by decide))) hr

/-- The hash after the whole pile merged: `removeFlute`'s `- ph` and `d - 1` merges. -/
theorem hash_full (h ph : BitVec 32) (d : Nat) (hd : 1 ≤ d) :
    h - ph * BitVec.ofNat 32 d = iterSub (h - ph) ph (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [iterSub_eq_mul, Nat.add_sub_cancel, BitVec.sub_sub,
    show BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k + 1 by simp [BitVec.ofNat_add], BitVec.mul_add]
  simp [BitVec.add_comm]

/-- **The merge block.**  Entry right after `mergeSetup`: hash after `removeFlute`
`hR = h - ph` in local 1, depth `d` in locals 3 and 7, the old hash `h` in local 6,
`base + d` in local 9, `1` in local 10, the top card `B` in local 11.  Exit: hash
`hR - m·ph`, flute `1 + m` in local 5, card `B + m` in local 9, depth `d - m` in
local 10. -/
theorem dmerge_blk {σ} (env : Env σ) (st : Store σ) (d B base m : Nat) (h ph : BitVec 32)
    (x0 x2 x4 x5 x8 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 : Val)
    (hbase : 2 ≤ base) (hsz : base + 5 ≤ st.mem.size) (hsz2 : st.mem.size < 2 ^ 32)
    (hd1 : 1 ≤ d) (hd5 : d ≤ 5) (hb : B < 64) (hm : m < d)
    (hg : ∀ i, i < m → (st.mem.get! (base + (d - i) - 2)).toNat = B + i + 1)
    (hx : 1 < d - m → (st.mem.get! (base + (d - m) - 2)).toNat ≠ B + m + 1) :
    ∃ y3 y6 y7 y12, ∀ rest r, Runs env rest
        ⟨st, [x0, .i32 (iterSub (h - ph) ph m), x2, y3, x4, .i32 (BitVec.ofNat 32 (1 + m)), y6, y7, x8,
          .i32 (BitVec.ofNat 32 (B + m)), .i32 (BitVec.ofNat 32 (d - m)), .i32 (BitVec.ofNat 32 B),
          y12, x13, x14, x15, x16, x17, x18, x19, .i32 ph, x21, x22, x23, x24,
          .i32 (BitVec.ofNat 32 base)], []⟩ r →
      Runs env (.block .empty mergeBlk :: rest)
        ⟨st, [x0, .i32 (h - ph), x2, .i32 (BitVec.ofNat 32 d), x4, x5, .i32 h, .i32 (BitVec.ofNat 32 d), x8,
          .i32 (BitVec.ofNat 32 (base + d)), .i32 (BitVec.ofNat 32 1), .i32 (BitVec.ofNat 32 B),
          x12, x13, x14, x15, x16, x17, x18, x19, .i32 ph, x21, x22, x23, x24,
          .i32 (BitVec.ofNat 32 base)], []⟩ r := by
  by_cases h1 : d = 1
  · -- depth 1: nothing to merge
    subst h1
    obtain rfl : m = 0 := by omega
    refine ⟨.i32 (BitVec.ofNat 32 1), .i32 h, .i32 (BitVec.ofNat 32 1), x12, fun rest r hr => ?_⟩
    refine Runs.block_head (sig := .br 0) (c1 := ?mb1) (np := 0) (nr := 0) (by rfl) ?b ?k
    case b =>
      simp only [mergeBlk, List.cons_append]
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
    refine ⟨.i32 (BitVec.ofNat 32 d), .i32 h, .i32 (BitVec.ofNat 32 d), x12, fun rest r hr => ?_⟩
    refine Runs.block_head (sig := .br 0) (c1 := ?mb2) (np := 0) (nr := 0) (by rfl) ?b2 ?k2
    case b2 =>
      simp only [mergeBlk, List.cons_append]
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
  have hpre : ∀ r', Runs env [.if_ .empty [.local_get 6, .local_set 1, .br 1] [], .i32_const 2,
        .local_set 7, .loop .empty mergeLoop, .local_get 6, .local_set 1]
      ⟨st, [x0, .i32 (h - ph), x2, .i32 (BitVec.ofNat 32 d), x4, .i32 (BitVec.ofNat 32 d),
          .i32 (h - ph * BitVec.ofNat 32 d), .i32 (BitVec.ofNat 32 d), x8, .i32 (BitVec.ofNat 32 (B + 1)),
          .i32 (BitVec.ofNat 32 (2 - 1)), .i32 (BitVec.ofNat 32 B), x12, x13, x14, x15, x16, x17, x18, x19,
          .i32 ph, x21, x22, x23, x24, .i32 (BitVec.ofNat 32 base)],
        [.i32 (if decide (d < 3) = true then 1 else 0)]⟩ r' →
      Runs env mergeBlk
        ⟨st, [x0, .i32 (h - ph), x2, .i32 (BitVec.ofNat 32 d), x4, x5, .i32 h, .i32 (BitVec.ofNat 32 d), x8,
          .i32 (BitVec.ofNat 32 (base + d)), .i32 (BitVec.ofNat 32 1), .i32 (BitVec.ofNat 32 B),
          x12, x13, x14, x15, x16, x17, x18, x19, .i32 ph, x21, x22, x23, x24,
          .i32 (BitVec.ofNat 32 base)], []⟩ r' := by
    intro r' hr'
    simp only [mergeBlk, List.cons_append]
    iterate 3 wstep
    simp only [h1, decide_false, Bool.false_eq_true, if_false]
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
    simp only [afterBlock]
    iterate 11 wstep
    simp only [hg0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
    simp only [afterBlock, mergeRest]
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
    refine ⟨.i32 (BitVec.ofNat 32 2), .i32 (h - ph * BitVec.ofNat 32 2), .i32 (BitVec.ofNat 32 2), x12,
      fun rest r hr => ?_⟩
    rw [show iterSub (h - ph) ph 1 = h - ph * BitVec.ofNat 32 2 from (hash_full h ph 2 (by omega)).symm]
      at hr
    refine Runs.block_head (sig := .br 0) (c1 := ?mbC) (np := 0) (nr := 0) (by rfl) (hpre _ ?ifC) ?kC
    case ifC =>
      refine Runs.if_head_then (sig := ?sgC) (c1 := ?ccC) (np := 0) (nr := 0) (by rfl) rfl
        (by decide) ?thnC ?aftC
      case thnC =>
        iterate 2 wstep
        exact Runs.br_head _
      case aftC => rfl
    case kC => exact hr
  · -- depth at least 3: the loop
    obtain ⟨y3', y12', hloop⟩ := dmerge_loop env st d B base m (h - ph) ph x0 x2 x4
      (.i32 (h - ph * BitVec.ofNat 32 d)) x8 (.i32 (BitVec.ofNat 32 B)) x13 x14 x15 x16 x17 x18 x19 x21
      x22 x23 x24 hbase hsz hsz2 hd5 hb (by omega) hm hg hx (m - 1) 1 rfl (Nat.le_refl 1) (by omega) (by omega)
      x12
    rw [show d - 1 + 1 = d by omega] at hloop
    have hhead : ∀ r', Runs env (.loop .empty mergeLoop :: [.local_get 6, .local_set 1])
        ⟨st, [x0, .i32 (iterSub (h - ph) ph (1 - 1)), x2, .i32 (BitVec.ofNat 32 d), x4,
          .i32 (BitVec.ofNat 32 d), .i32 (h - ph * BitVec.ofNat 32 d), .i32 (BitVec.ofNat 32 (1 + 1)), x8,
          .i32 (BitVec.ofNat 32 (B + 1)), .i32 (BitVec.ofNat 32 1), .i32 (BitVec.ofNat 32 B), x12, x13,
          x14, x15, x16, x17, x18, x19, .i32 ph, x21, x22, x23, x24, .i32 (BitVec.ofNat 32 base)], []⟩ r' →
        Runs env mergeBlk
        ⟨st, [x0, .i32 (h - ph), x2, .i32 (BitVec.ofNat 32 d), x4, x5, .i32 h, .i32 (BitVec.ofNat 32 d), x8,
          .i32 (BitVec.ofNat 32 (base + d)), .i32 (BitVec.ofNat 32 1), .i32 (BitVec.ofNat 32 B),
          x12, x13, x14, x15, x16, x17, x18, x19, .i32 ph, x21, x22, x23, x24,
          .i32 (BitVec.ofNat 32 base)], []⟩ r' := by
      intro r' hr'
      apply hpre
      simp only [show ¬ d < 3 by omega, decide_false, Bool.false_eq_true, if_false]
      apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
      simp only [afterBlock]
      iterate 2 wstep
      exact hr'
    by_cases hlast : 1 < d - m
    · simp only [hlast, if_true] at hloop
      refine ⟨y3', .i32 (h - ph * BitVec.ofNat 32 d), .i32 (BitVec.ofNat 32 (m + 1)), y12',
        fun rest r hr => ?_⟩
      rw [Nat.add_comm 1 m] at hr
      exact Runs.block_head (np := 0) (nr := 0) (by rfl) (hhead _ (Runs.cons_abrupt hloop (by simp))) hr
    · simp only [hlast, if_false] at hloop
      obtain rfl : m = d - 1 := by omega
      refine ⟨y3', .i32 (h - ph * BitVec.ofNat 32 d), .i32 (BitVec.ofNat 32 (d - 1 + 1)), y12',
        fun rest r hr => ?_⟩
      rw [← hash_full h ph d hd1, Nat.add_comm 1 (d - 1)] at hr
      refine Runs.block_head (sig := .normal) (c1 := ?mbD) (np := 0) (nr := 0) (by rfl)
        (hhead _ (Runs.cons hloop ?tlD)) ?kD
      case tlD =>
        wstep; wstep
        exact Runs.nil _
      case kD => exact hr

/-! ## The freed loop -/

theorem u8_bv_sub_one (w : BitVec 32) : UInt8.ofNat (w - 1#32).toNat = UInt8.ofNat w.toNat - 1 := by
  apply UInt8.toNat_inj.1
  simp only [UInt8.toNat_ofNat', BitVec.toNat_sub, UInt8.toNat_sub, show (1 : UInt8).toNat = 1 from rfl]
  have := w.isLt
  simp only [BitVec.toNat_ofNat] at *
  omega

/-- Freed-loop iteration `j` (`j` cards freed, the guard holds at `pc0 - j`): `usedSpace`
(also kept, as a 32-bit value `w`, in local 7) one lower per freed card. -/
theorem dfreed_loop {σ} (env : Env σ) (st : Store σ) (F s pc0 a0 fl0 f : Nat) (u0 : UInt8)
    (M0 : ByteArray) (x0 x1 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 : Val)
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
    ∀ n j, f - j = n + 1 → ∀ (Mj : ByteArray) (w : BitVec 32) (y6 : Val),
      Mj.size = M0.size → (∀ a, a ≠ F + 44 → Mj.get! a = M0.get! a) →
      Mj.get! (F + 44) = u0 - UInt8.ofNat j → UInt8.ofNat w.toNat = u0 - UInt8.ofNat j →
      ∃ sig Mf y7, Mf.size = M0.size ∧ (∀ a, a ≠ F + 44 → Mf.get! a = M0.get! a) ∧
        Mf.get! (F + 44) = u0 - UInt8.ofNat f ∧ (sig = .normal ∨ sig = .br 0) ∧
        RunsI env (.loop .empty freedLoop)
          ⟨{ st with mem := Mj }, [x0, x1, .i32 (BitVec.ofNat 32 F), .i32 (BitVec.ofNat 32 (pc0 - j)),
            .i32 (BitVec.ofNat 32 (F + 16)), .i32 (BitVec.ofNat 32 (fl0 + j)), y6, .i32 w, x8, x9, x10,
            .i32 (BitVec.ofNat 32 (F + 36 + s)), x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22,
            x23, x24, x25], []⟩
          (sig, ⟨{ st with mem := Mf }, [x0, x1, .i32 (BitVec.ofNat 32 F),
            .i32 (BitVec.ofNat 32 (pc0 - f)), .i32 (BitVec.ofNat 32 (F + 16)),
            .i32 (BitVec.ofNat 32 (fl0 + f)), .i32 (BitVec.ofNat 32 a0), y7, x8, x9, x10,
            .i32 (BitVec.ofNat 32 (F + 36 + s)), x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22,
            x23, x24, x25], []⟩) := by
  have ha0 : a0 < 256 := haces ▸ (M0.get! (F + 36 + s)).toNat_lt
  intro n
  induction n with
  | zero =>
    intro j hn Mj w y6 hMs hMf hMu hw
    have hj : j + 1 = f := by omega
    subst hj
    have hun : u0 - UInt8.ofNat j - 1 = u0 - UInt8.ofNat (j + 1) := by
      rw [UInt8.sub_sub, UInt8.ofNat_add]; rfl
    simp only [freedLoop]
    by_cases hA : pc0 - j - 1 ≤ a0
    · refine ⟨.br 0, Mj.set! (F + 44) (u0 - UInt8.ofNat (j + 1)), .i32 (w - 1#32), by simp [hMs],
        fun a ha => by rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha), hMf a ha],
        by rw [ByteArray.get!_set!_same _ _ _ (by omega)], Or.inr rfl, ?_⟩
      refine RunsI.of_eq (RunsI.loop_out (c1 := ?c1) (k := 0) (np := 0) (nr := 0) (by rfl) ?body) ?eq
      case body =>
        iterate 6 wstep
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
        iterate 6 wstep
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
    intro j hn Mj w y6 hMs hMf hMu hw
    have hgj1 := hG (j + 1) (by omega)
    have hgj := hG j (by omega)
    have hun : u0 - UInt8.ofNat j - 1 = u0 - UInt8.ofNat (j + 1) := by
      rw [UInt8.sub_sub, UInt8.ofNat_add]; rfl
    have hbody : Runs env freedLoop
        ⟨{ st with mem := Mj }, [x0, x1, .i32 (BitVec.ofNat 32 F), .i32 (BitVec.ofNat 32 (pc0 - j)),
          .i32 (BitVec.ofNat 32 (F + 16)), .i32 (BitVec.ofNat 32 (fl0 + j)), y6, .i32 w, x8, x9, x10,
          .i32 (BitVec.ofNat 32 (F + 36 + s)), x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22,
          x23, x24, x25], []⟩
        (.br 0, ⟨{ st with mem := Mj.set! (F + 44) (u0 - UInt8.ofNat (j + 1)) },
          [x0, x1, .i32 (BitVec.ofNat 32 F), .i32 (BitVec.ofNat 32 (pc0 - j - 1)),
          .i32 (BitVec.ofNat 32 (F + 16)), .i32 (BitVec.ofNat 32 (fl0 + j + 1)),
          .i32 (BitVec.ofNat 32 a0), .i32 (w - 1#32), x8, x9, x10,
          .i32 (BitVec.ofNat 32 (F + 36 + s)), x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22,
          x23, x24, x25], []⟩) := by
      simp only [freedLoop]
      iterate 6 wstep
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
    obtain ⟨sig, Mf, y7, hfs, hff, hfu, hsig, hr⟩ := ih (j + 1) (by omega)
      (Mj.set! (F + 44) (u0 - UInt8.ofNat (j + 1))) (w - 1#32) (.i32 (BitVec.ofNat 32 a0))
      (by simp [hMs])
      (fun a ha => by rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha), hMf a ha])
      (by rw [ByteArray.get!_set!_same _ _ _ (by omega)])
      (by rw [u8_bv_sub_one, hw, hun])
    refine ⟨sig, Mf, y7, hfs, hff, hfu, hsig, ?_⟩
    rw [show pc0 - (j + 1) = pc0 - j - 1 by omega, show fl0 + (j + 1) = fl0 + j + 1 by omega] at hr
    exact RunsI.loop_again (np := 0) (nr := 0) (by rfl) hbody hr

/-- **The freed block.**  Entry after the merge block: flute `fl0` in local 5, the top
card `B` in local 11, `F + 36` (aces) in local 13, the suit `s` in local 14. -/
theorem dfreed_blk {σ} (env : Env σ) (st : Store σ) (F s b0 a0 fl0 f : Nat) (u0 : UInt8)
    (x0 x1 x8 x9 x10 x12 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 y3 y6 y7 : Val)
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
    ∃ Mf y7', Mf.size = st.mem.size ∧ (∀ a, a ≠ F + 44 → Mf.get! a = st.mem.get! a) ∧
      Mf.get! (F + 44) = u0 - UInt8.ofNat f ∧
      ∀ rest r, Runs env rest
          ⟨{ st with mem := Mf }, [x0, x1, .i32 (BitVec.ofNat 32 F), .i32 (BitVec.ofNat 32 (b0 - 1 - f)),
            .i32 (BitVec.ofNat 32 (F + 16)), .i32 (BitVec.ofNat 32 (fl0 + f)), .i32 (BitVec.ofNat 32 a0),
            y7', x8, x9, x10, .i32 (BitVec.ofNat 32 (F + 36 + s)), x12, .i32 (BitVec.ofNat 32 (F + 36)),
            .i32 (BitVec.ofNat 32 s), x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25], []⟩ r →
        Runs env (.block .empty freedBlk :: rest)
          ⟨st, [x0, x1, .i32 (BitVec.ofNat 32 F), y3, .i32 (BitVec.ofNat 32 (F + 16)),
            .i32 (BitVec.ofNat 32 fl0), y6, y7, x8, x9, x10, .i32 (BitVec.ofNat 32 b0), x12,
            .i32 (BitVec.ofNat 32 (F + 36)), .i32 (BitVec.ofNat 32 s), x15, x16, x17, x18, x19, x20,
            x21, x22, x23, x24, x25], []⟩ r := by
  have ha0 : a0 < 256 := haces ▸ (st.mem.get! (F + 36 + s)).toNat_lt
  -- the entry: compute `prevCard`, load `aces[suit]`, first check
  have hentry : ∀ r', Runs env (.br_if 0 :: (freedBlk.drop 12))
      ⟨st, [x0, x1, .i32 (BitVec.ofNat 32 F), .i32 (BitVec.ofNat 32 (b0 - 1)),
        .i32 (BitVec.ofNat 32 (F + 16)), .i32 (BitVec.ofNat 32 fl0), .i32 (BitVec.ofNat 32 a0), y7, x8,
        x9, x10, .i32 (BitVec.ofNat 32 (F + 36 + s)), x12, .i32 (BitVec.ofNat 32 (F + 36)),
        .i32 (BitVec.ofNat 32 s), x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25],
        [.i32 (if decide (b0 - 1 ≤ a0) = true then 1 else 0)]⟩ r' →
      Runs env freedBlk
        ⟨st, [x0, x1, .i32 (BitVec.ofNat 32 F), y3, .i32 (BitVec.ofNat 32 (F + 16)),
          .i32 (BitVec.ofNat 32 fl0), y6, y7, x8, x9, x10, .i32 (BitVec.ofNat 32 b0), x12,
          .i32 (BitVec.ofNat 32 (F + 36)), .i32 (BitVec.ofNat 32 s), x15, x16, x17, x18, x19, x20,
          x21, x22, x23, x24, x25], []⟩ r' := by
    intro r' hr'
    simp only [freedBlk]
    iterate 9 wstep
    rw [haces]
    iterate 2 wstep
    exact hr'
  have hcp0 := hcp (b0 - 1) (by omega)
  -- the second check, after the first one passed
  have hsecond : a0 < b0 - 1 → ∀ r', Runs env (.br_if 0 :: (freedBlk.drop 21))
      ⟨st, [x0, x1, .i32 (BitVec.ofNat 32 F), .i32 (BitVec.ofNat 32 (b0 - 1)),
        .i32 (BitVec.ofNat 32 (F + 16)), .i32 (BitVec.ofNat 32 fl0), .i32 (BitVec.ofNat 32 a0), y7, x8,
        x9, x10, .i32 (BitVec.ofNat 32 (F + 36 + s)), x12, .i32 (BitVec.ofNat 32 (F + 36)),
        .i32 (BitVec.ofNat 32 s), x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25],
        [.i32 (if decide ((st.mem.get! (b0 - 1 + 2098688)).toNat <
            (st.mem.get! (F + 16 + (st.mem.get! (b0 - 1 + 2098624)).toNat)).toNat) = true
          then 1 else 0)]⟩ r' →
      Runs env freedBlk
        ⟨st, [x0, x1, .i32 (BitVec.ofNat 32 F), y3, .i32 (BitVec.ofNat 32 (F + 16)),
          .i32 (BitVec.ofNat 32 fl0), y6, y7, x8, x9, x10, .i32 (BitVec.ofNat 32 b0), x12,
          .i32 (BitVec.ofNat 32 (F + 36)), .i32 (BitVec.ofNat 32 s), x15, x16, x17, x18, x19, x20,
          x21, x22, x23, x24, x25], []⟩ r' := by
    intro hlt r' hr'
    apply hentry
    refine Runs.br_if_not (s := []) ?_ ?_
    · simp [show ¬ b0 - 1 ≤ a0 by omega]
    simp only [freedBlk, List.drop]
    iterate 8 wstep
    exact hr'
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨st.mem, y7, rfl, fun _ _ => rfl,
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
    obtain ⟨sig, Mf, y7', hfs, hff, hfu, hsig, hloop⟩ := dfreed_loop env st F s (b0 - 1) a0 fl0 f u0
      st.mem x0 x1 x8 x9 x10 x12 (.i32 (BitVec.ofNat 32 (F + 36))) (.i32 (BitVec.ofNat 32 s)) x15 x16
      x17 x18 x19 x20 x21 x22 x23 x24 x25 hF hsz hsz2 hs (by omega) hfl hf hcp haces hG hx (f - 1) 0
      (by omega) st.mem (BitVec.ofNat 32 u0.toNat) (.i32 (BitVec.ofNat 32 a0)) rfl (fun _ _ => rfl)
      (by rw [hu, show UInt8.ofNat 0 = 0 from rfl, UInt8.sub_zero])
      (by rw [show UInt8.ofNat 0 = 0 from rfl, UInt8.sub_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := u0.toNat_lt; omega), UInt8.ofNat_toNat])
    refine ⟨Mf, y7', hfs, hff, hfu, fun rest r hr => ?_⟩
    rw [Nat.sub_zero, Nat.add_zero] at hloop
    have hrun : ∀ r', Runs env [.loop .empty freedLoop]
        ⟨st, [x0, x1, .i32 (BitVec.ofNat 32 F), .i32 (BitVec.ofNat 32 (b0 - 1)),
          .i32 (BitVec.ofNat 32 (F + 16)), .i32 (BitVec.ofNat 32 fl0), .i32 (BitVec.ofNat 32 a0),
          .i32 (BitVec.ofNat 32 u0.toNat), x8, x9, x10, .i32 (BitVec.ofNat 32 (F + 36 + s)), x12,
          .i32 (BitVec.ofNat 32 (F + 36)), .i32 (BitVec.ofNat 32 s), x15, x16, x17, x18, x19, x20, x21,
          x22, x23, x24, x25], []⟩ r' →
        Runs env freedBlk
          ⟨st, [x0, x1, .i32 (BitVec.ofNat 32 F), y3, .i32 (BitVec.ofNat 32 (F + 16)),
            .i32 (BitVec.ofNat 32 fl0), y6, y7, x8, x9, x10, .i32 (BitVec.ofNat 32 b0), x12,
            .i32 (BitVec.ofNat 32 (F + 36)), .i32 (BitVec.ofNat 32 s), x15, x16, x17, x18, x19, x20,
            x21, x22, x23, x24, x25], []⟩ r' := by
      intro r' hr'
      refine hsecond (by omega) _ (Runs.br_if_not (s := []) ?_ ?_)
      · simp [show ¬ (st.mem.get! (b0 - 1 + 2098688)).toNat <
          (st.mem.get! (F + 16 + (st.mem.get! (b0 - 1 + 2098624)).toNat)).toNat by omega]
      simp only [freedBlk, List.drop]
      iterate 3 wstep
      rw [hu]
      exact hr'
    rcases hsig with rfl | rfl
    · exact Runs.block_head (np := 0) (nr := 0) (by rfl) (hrun _ (Runs.cons hloop (Runs.nil _))) hr
    · exact Runs.block_head (np := 0) (nr := 0) (by rfl) (hrun _ (Runs.cons_abrupt hloop (by simp))) hr

end Wasm.DrainMerge
