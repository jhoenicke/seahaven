import Seahaven.Wasm.Binary
import Seahaven.Wasm.SolverModule

/-!
# Decoding the deployed binary

`decode_solver`: the decoder (`Wasm.decodeModule`, part of the trusted semantics) applied to
the bytes of `static/solver.wasm` gives `SolverCode.solverModule`.  Checked by the kernel,
which runs the decoder on the 15376 bytes.
-/

namespace Wasm.Decoded

open Wasm Binary SolverCode

set_option maxRecDepth 200000 in
theorem decode_solver : decodeModule solverBytes = .ok solverModule := by kernel_rfl

end Wasm.Decoded

namespace Wasm.Decoded

open Wasm SolverCode

/-! ## The module facts the simulation proofs assume -/

theorem imports_length : solverModule.imports.length = 2 := rfl
theorem import1 : solverModule.imports[1]? = some ⟨"a", "b", 1⟩ := rfl
theorem type0 : solverModule.types[0]? = some ⟨[.i32], [.i32]⟩ := rfl
theorem type1 : solverModule.types[1]? = some ⟨[.i32, .i32], []⟩ := rfl
theorem type2 : solverModule.types[2]? = some ⟨[.i32, .i32], [.i32]⟩ := rfl
theorem funcs0 : solverModule.funcs[0]? = some func2 := rfl
theorem funcs4 : solverModule.funcs[4]? = some func6 := rfl
theorem funcs6 : solverModule.funcs[6]? = some func8 := rfl
theorem funcs7 : solverModule.funcs[7]? = some func9 := rfl

end Wasm.Decoded
