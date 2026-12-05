-- This module serves as the root of the `Seahaven` library.
-- Import modules here that should be built as part of the library.
import Seahaven.SolverIsCorrect
-- The deployed `static/solver.wasm` against the same specification
-- (`WebassemblyProof/Correct.lean`: `wasm_correct : WasmCorrectness`).
import Seahaven.WebassemblyProof.Correct
