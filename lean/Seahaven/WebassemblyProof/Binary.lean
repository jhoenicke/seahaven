import Seahaven.Webassembly.IncludeBin
import Seahaven.Webassembly.Code
import Wasm.Decode

/-!
# The deployed binary of the hand-written solver

`solverBytes` is the deployed wasm file, read when this file is built; `decode_solver`: the
trusted decoder turns it into `Code.solverModule`, checked by the kernel.
-/

namespace Seahaven.WebassemblyProof.Binary

open Wasm Seahaven.Webassembly

set_option maxRecDepth 200000

/-- The deployed binary. -/
def solverBytes : ByteArray := include_bin% "../../../static/solver-hand.wasm"

theorem solverBytes_size : solverBytes.size = 2965 := by decide +kernel

set_option maxRecDepth 200000 in
theorem decode_solver : decodeModule solverBytes = .ok Code.solverModule := by kernel_rfl

end Seahaven.WebassemblyProof.Binary
