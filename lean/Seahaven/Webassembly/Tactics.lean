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

end Seahaven.Webassembly
