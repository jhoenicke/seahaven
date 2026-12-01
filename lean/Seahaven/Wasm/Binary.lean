import Seahaven.Webassembly.IncludeBin
import Wasm.Decode

/-!
# The deployed binary

`solverBytes` is `static/solver.wasm`, read when this file is built.
-/

namespace Wasm.Binary

set_option maxRecDepth 200000

/-- `static/solver.wasm`, as deployed. -/
def solverBytes : ByteArray := include_bin% "../../../static/solver.wasm"

theorem solverBytes_size : solverBytes.size = 15376 := by decide +kernel

end Wasm.Binary
