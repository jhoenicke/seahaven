-- Root of the `Wasm` library: a WebAssembly semantics for the integer
-- subset, independent of the solver.  Together with `Seahaven/Rules.lean`
-- it is the trusted specification of the wasm verification.
import Wasm.Syntax
import Wasm.Decode
import Wasm.Encode
import Wasm.Numerics
import Wasm.Exec
import Wasm.Mono
import Wasm.MemLemmas
import Wasm.Step
import Wasm.Det
import Wasm.Frame
