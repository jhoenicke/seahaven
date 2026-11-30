-- This module serves as the root of the `Seahaven` library.
-- Import modules here that should be built as part of the library.
import Seahaven.SolverIsCorrect
-- The deployed `static/solver.wasm` against the same specification.  Building it runs the
-- decoder on the binary in the kernel (`Wasm/Decoded.lean`: about 2 minutes, 3.5 GB).
import Seahaven.Wasm.WasmProof
