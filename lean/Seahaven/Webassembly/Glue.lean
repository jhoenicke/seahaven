import Wasm.Exec

/-!
# The worker glue of the hand-written solver

Models `static/solver.js`: for each message `{funcName, data, callbackId}` it drops the
message if `data` is longer than the 64-byte input buffer, otherwise writes `data` to
address 0 and calls the export `funcName` with `data.length`.  For `solve` it posts
`data ++ [result]` back.  The module has no imports.
-/

namespace Seahaven.Webassembly.Glue
open Wasm

def host : Host Unit := ⟨fun _ _ _ => .trap "the module has no imports"⟩

def env (m : Module) : Env Unit := ⟨m, host⟩

/-- The store after the glue wrote `data` into the input buffer. -/
def writeInput (data : List UInt8) (st : Store Unit) : Store Unit :=
  { st with mem := (ByteArray.mk data.toArray).copySlice 0 st.mem 0 data.length }

/-- One message: `none` if it is rejected (too long), else the export's results. -/
def message (m : Module) (fuel : Nat) (func : String) (data : List UInt8)
    (st : Store Unit) : Res (Option (List Val) × Store Unit) :=
  if data.length > 64 then .ok (none, st) else do
  let fi ← Res.ofOption (m.exportedFunc? func) s!"no export {func}"
  let (r, st) ← invoke (env m) fuel fi [.i32 (BitVec.ofNat 32 data.length)] (writeInput data st)
  pure (some r, st)

end Seahaven.Webassembly.Glue
