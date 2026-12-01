import Seahaven.Interface
import Seahaven.WebassemblyProof.Binary
import Seahaven.Webassembly.Glue

open Rules Wasm Seahaven.Webassembly

/-!
# Correctness of the hand-written solver binary

The statement `SolverCorrectness.Correctness`, restated for the deployed wasm as the website
runs it: the module is what the decoder makes of the deployed bytes (`Binary.solverBytes`),
and the solver is called through the worker glue `Glue.message` (`static/solver.js`: write the
message into the 64-byte input buffer at address 0, call the export with its length).  Nothing
here refers to the Lean model `Solver.lean`; this file, `Rules.lean`, `Interface.lean`, the
wasm semantics (`Wasm/Syntax`, `Wasm/Numerics`, `Wasm/Exec`), the decoder (`Wasm/Decode`), the
file reader (`IncludeBin`) and the glue model (`Webassembly/Glue`) are what has to be trusted.
-/

namespace HandWasmCorrectness

/-- **The deployed binary is correct.**  The bytes decode to a module `m` with invariants
`inv0` (holds after instantiation; implied by `inv1`) and `inv1 shuffle` (the solver was
initialized with `shuffle`):

* the message `initcard` with the shuffle answers `0` and establishes `inv1 shuffle`;
* under `inv1 shuffle`, the message `solve` with the encoding of a state reachable from the
  shuffle's deal terminates, keeps `inv1 shuffle`, and answers `0` (SUCCESS) if the state is
  solvable and `2` (NOMOVE) if it is not. -/
def WasmCorrectness : Prop :=
  ∃ m : Module, decodeModule Seahaven.WebassemblyProof.Binary.solverBytes = .ok m ∧
  ∃ inv0 : Store Unit → Prop,
  ∃ inv1 : Shuffle → Store Unit → Prop,
  (∀ st, instantiate m () = .ok st → inv0 st)
  ∧ ∀ (shuffle : Shuffle) (st : Store Unit),
    (inv1 shuffle st → inv0 st)
    ∧ (inv0 st → ∃ fuel st', Glue.message m fuel "initcard" shuffle.vector.toList st =
        .ok (some [.i32 (BitVec.ofNat 32 0)], st') ∧ inv1 shuffle st')
    ∧ (inv1 shuffle st → ∀ s : State, isReachable (init shuffle.perm) s →
        ∃ (fuel : Nat) (st' : Store Unit) (res : Nat),
          Glue.message m fuel "solve" (pilesKingsFromState s).toList st =
            .ok (some [.i32 (BitVec.ofNat 32 res)], st') ∧
          inv1 shuffle st' ∧
          ((res = 2 ∧ ¬ isSolvable s) ∨ (res = 0 ∧ isSolvable s)))

end HandWasmCorrectness
