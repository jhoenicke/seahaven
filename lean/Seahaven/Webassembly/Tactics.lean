import Wasm.Step
import Seahaven.Webassembly.AsmAttr

/-!
# Stepping tactics for the hand-written module

`hstep` is `wstep` with a stronger side-condition discharger `hdisch`: it first drops
`x % 2^32` when `x < 2^32` (proved by `omega`), because `omega` alone loses
`x / 2^32 ≥ 0` for compound `x` and then fails on address bounds such as
`(pile * 5 + d) % 2^32 + 2098751 ≤ size`.
-/

namespace Seahaven.Webassembly
open Wasm

macro "hdisch" : tactic =>
  `(tactic| first
    | ((try simp (disch := omega) only [Width.bytes, BitVec.toNat_add, toNat_ofNat32,
        ByteArray.size_set!, writeLE_size, Nat.reducePow, List.length_set, Nat.mod_eq_of_lt]) <;>
        omega)
    | (with_reducible apply byte_lt_of_le; decide))

/-- Execute the next non-control instruction of a `Runs` goal. -/
macro "hstep" : tactic => `(tactic| (apply Runs.step; (try simp (disch := hdisch) only [execSimple_store8_ofNat, execSimple_store8, execSimple_load8u, execSimple_fill, execSimple_load32, execSimple_load16u, execSimple_store32, execSimple_store16]); simp (config := { failIfUnchanged := false }) (disch := hdisch) only [wasm_step, bind, pure, nat_mod_small, Nat.reduceLT, Nat.reduceAdd, Nat.reduceMod, Nat.reducePow]))

/-- `hstep` with extra simp facts. -/
syntax "hstep" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| hstep [$hs,*]) => `(tactic| (apply Runs.step; (try simp (disch := hdisch) only [execSimple_store8_ofNat, execSimple_store8, execSimple_load8u, execSimple_fill, execSimple_load32, execSimple_load16u, execSimple_store32, execSimple_store16, $hs,*]); simp (config := { failIfUnchanged := false }) (disch := hdisch) only [wasm_step, bind, pure, nat_mod_small, Nat.reduceLT, Nat.reduceAdd, Nat.reduceMod, Nat.reducePow, $hs,*]))

/-! ## More comparisons -/

@[wasm_step] theorem relop_gt_u_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Num.relop .gt_u (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (b < a) := by
  simp [Num.relop, BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

@[wasm_step] theorem relop_gt_s_ofNat {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    Num.relop .gt_s (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (b < a) := by
  simp only [Num.relop, BitVec.slt, decide_eq_decide, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
  rw [if_pos (by omega), if_pos (by omega)]
  omega

/-- `a - b > 0` (signed) fails for `a < b`. -/
theorem gt_s_neg {a b : Nat} (hab : a < b) (hb : b < 2 ^ 31) :
    Num.relop .gt_s (BitVec.ofNat 32 a - BitVec.ofNat 32 b) 0#32 = false := by
  simp only [Num.relop, BitVec.slt, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
  split <;> split <;> omega

/-- `a - b ≠ 0` for `a < b`. -/
theorem eqz_neg {a b : Nat} (hab : a < b) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0#32) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)] at this
  simp at this; omega

end Seahaven.Webassembly
