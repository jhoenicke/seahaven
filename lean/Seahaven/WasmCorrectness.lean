import Seahaven.Interface
import Seahaven.Wasm.Binary
import Seahaven.Wasm.Emscripten

open Rules Wasm Wasm.Emscripten

/-!
# Correctness of the deployed solver binary

The statement `SolverCorrectness.Correctness`, restated for `static/solver.wasm` as the
website runs it: the module is what the decoder makes of the deployed bytes
(`Binary.solverBytes`), and the solver is called through its exports `e` (`initcard`) and `f`
(`solve`) as emscripten's worker glue does (`Emscripten`).  Nothing here refers to the Lean
model `Solver.lean`; this file, `Rules.lean`, `Interface.lean`, the wasm semantics
(`Wasm/Syntax`, `Wasm/Numerics`, `Wasm/Exec`), the decoder (`Wasm/Decode`) and the glue model
(`Seahaven/Wasm/Emscripten`) are what has to be trusted.

**The allocator is part of the environment.**  Before each call the glue asks the module's
allocator (export `g`, emscripten's dlmalloc) for a buffer and copies the query into it.  The
allocator is not verified; the statement holds for every behaviour of it that stays in its own
memory: `Prepared` allows any change to the allocator-owned bytes (the `sbrk` pointer area
1460–1471, and everything from 2098812 on: `errno`, the allocator state, the shadow stack and
the heap), requires the stack pointer and the memory size to be unchanged, and puts the query
at any heap address (from 2164848 on).
-/

namespace WasmCorrectness

/-- Bytes the allocator (and the glue's buffer) may change between calls. -/
def AllocOwned (a : Nat) : Prop := (1460 ≤ a ∧ a < 1472) ∨ 2098812 ≤ a

/-- The start of the heap (the stack pointer's initial value). -/
def heapBase : Nat := 2164848

/-- What may happen before a call with query `data`: the allocator changes its own bytes
and returns the buffer `e` in the heap, and the glue copies `data` there. -/
def Prepared (data : List UInt8) (st st1 : Store HostState) (e : BitVec 32) : Prop :=
  st1.mem.size = st.mem.size ∧ st1.memMax = st.memMax ∧ st1.globals = st.globals ∧
  st1.host.responses = st.host.responses ∧
  heapBase ≤ e.toNat ∧ e.toNat + data.length ≤ st.mem.size ∧
  (∀ i (h : i < data.length), st1.mem.get! (e.toNat + i) = data[i]) ∧
  (∀ a, ¬ AllocOwned a → st1.mem.get! a = st.mem.get! a)

/-- **The deployed binary is correct.**  The bytes decode to a module `m` with invariants
`inv0` (holds after instantiation and the constructors, export `d`, which the glue calls
once at start-up; implied by `inv1`) and `inv1 shuffle` (the solver was
initialized with `shuffle`):

* calling `initcard` (export `e`) with the shuffle establishes `inv1 shuffle`;
* under `inv1 shuffle`, calling `solve` (export `f`) on the encoding of a state reachable
  from the shuffle's deal terminates, keeps `inv1 shuffle`, and posts one response: the
  query followed by `0` (SUCCESS) if the state is solvable and `2` (NOMOVE) if it is not.

Both hold whatever the allocator did before the call, within `Prepared`. -/
def WasmCorrectness : Prop :=
  ∃ m : Module, decodeModule Binary.solverBytes = .ok m ∧
  ∃ inv0 : Store HostState → Prop,
  ∃ inv1 : Shuffle → Store HostState → Prop,
  (∀ st, instantiate m ({} : HostState) = .ok st →
    ∃ fuel st', callExport m fuel "d" [] st = .ok ([], st') ∧ inv0 st')
  ∧ ∀ (shuffle : Shuffle) (st : Store HostState),
    (inv1 shuffle st → inv0 st)
    ∧ (inv0 st → ∀ st1 e, Prepared shuffle.vector.toList st st1 e →
        ∃ fuel st', callExport m fuel "e" [.i32 e, .i32 (BitVec.ofNat 32 52)] st1 = .ok ([], st') ∧
          inv1 shuffle st')
    ∧ (inv1 shuffle st → ∀ s : State, isReachable (init shuffle.perm) s →
        ∀ st1 e, Prepared (pilesKingsFromState s).toList st st1 e →
        ∃ fuel st' res,
          callExport m fuel "f" [.i32 e, .i32 (BitVec.ofNat 32 11)] st1 = .ok ([], st') ∧
          inv1 shuffle st' ∧
          st'.host.responses = ((pilesKingsFromState s).toList ++ [res]) :: st1.host.responses ∧
          ((res = 2 ∧ ¬ isSolvable s) ∨ (res = 0 ∧ isSolvable s)))

end WasmCorrectness
