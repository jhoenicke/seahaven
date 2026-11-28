import Wasm.Exec

/-!
# The emscripten worker embedding of the solver

Models how `static/solver.js` (emscripten `BUILD_AS_WORKER` glue) drives the
module:

* imports `a.a` = abort on out-of-memory, `a.b` = `emscripten_worker_respond`;
* for each message `{funcName, data}` the glue calls the exported allocator
  `g` as `e := g(e, data.length)` (a `realloc` of the previous buffer), copies
  `data` into memory at `e`, and calls the exported function (`e` = initcard,
  `f` = solve) with `(e, data.length)`.

The host part of the store records the responses the module posts back.
-/

namespace Wasm.Emscripten

/-- Host state: responses posted so far (newest first), and the glue's
buffer pointer `e`. -/
structure HostState where
  responses : List (List UInt8) := []
  buffer    : BitVec 32 := 0

def host (m : Module) : Host HostState where
  call fi args st :=
    match m.imports[fi]?, args with
    | some ⟨"a", "a", _⟩, _ => .trap "abort: OOM"
    | some ⟨"a", "b", _⟩, [.i32 ptr, .i32 len] =>
      let bytes := (st.mem.extract ptr.toNat (ptr.toNat + len.toNat)).toList
      if ptr.toNat + len.toNat > st.mem.size then .trap "respond: out of bounds"
      else .ok ([], { st with host := { st.host with responses := bytes :: st.host.responses } })
    | _, _ => .trap "unknown import"

def env (m : Module) : Env HostState := { module := m, host := host m }

def callExport (m : Module) (fuel : Nat) (name : String) (args : List Val)
    (st : Store HostState) : Res (List Val × Store HostState) := do
  let fi ← Res.ofOption (m.exportedFunc? name) s!"no export {name}"
  invoke (env m) fuel fi args st

/-- One worker message: allocate, copy the data, call `func`. -/
def message (m : Module) (fuel : Nat) (func : String) (data : List UInt8)
    (st : Store HostState) : Res (Store HostState) := do
  let len := BitVec.ofNat 32 data.length
  let (res, st) ← callExport m fuel "g" [.i32 st.host.buffer, .i32 len] st
  let e ← match res with
    | [.i32 e] => pure e
    | _ => Res.trap "allocator returned no pointer"
  if e.toNat + data.length > st.mem.size then Res.trap "buffer out of bounds" else
  let st := { st with mem := (ByteArray.mk data.toArray).copySlice 0 st.mem e.toNat data.length,
                      host := { st.host with buffer := e } }
  let (_, st) ← callExport m fuel func [.i32 e, .i32 len] st
  pure st

end Wasm.Emscripten
