import Seahaven.Wasm.DrainLoop

/-!
# The contract of func 6 (`recCheckSolvable`)

Func 8 is proved against this statement; func 6's own proof (an induction on `n`, the
same `DepthSum` bound `RecCheckSpec.recCheckSolvableSpec` inducts on) discharges it.

* The memo table is related **bit for bit**: before the call the hashmap region holds
  `g.hashmap`, afterwards `g'.hashmap`, where `g'` is the state Lean's
  `recCheckSolvable p` ends in.  Everything the memo *means* stays on the Lean side.
* The statistics counters `hit`/`miss` are not related (the wasm bumps them, the Lean
  `getSlot` does not); the frame clause lets them change.
* **Stack**: func 6 takes a 48-byte frame per level, and every recursive call is on a
  position with strictly smaller `DepthSum` (`move_merged`), so `n > DepthSum p` levels
  fit when `2099400 + 48 * n ≤ SP`.  Below `2099400` lie the allocator state and the
  globals, which the shadow stack (it grows down, unchecked) must never reach.
* The result is exact: func 6 returns `solvable & 65535`.
-/

namespace Wasm.Func6Contract

open Wasm SolverLayout Solver SolverSpec

/-- The memo table in memory, bit for bit. -/
def HashAt (mem : ByteArray) (hm : Vector UInt16 BIG_HASH_SIZE) : Prop :=
  ∀ i (h : i < BIG_HASH_SIZE), u16 mem (hashmapAddr + 2 * i) = hm[i].toNat

/-- The bytes func 6 may change: the memo table, the `hit`/`miss` counters, and the
stack below `SP`, down to `n` frames of 48 bytes. -/
def F6Writable (SP n a : Nat) : Prop :=
  (hashmapAddr ≤ a ∧ a < hashmapAddr + 2 * BIG_HASH_SIZE) ∨
  (hitAddr ≤ a ∧ a < missAddr + 4) ∨
  (SP - 48 * n ≤ a ∧ a < SP)

/-- **The contract of func 6.**  Whenever Lean's `recCheckSolvable p` returns `v`
(in state `g'`), calling func 6 on a struct holding `p` returns `v`, leaves the memo
table holding `g'.hashmap`, restores the stack pointer, and changes no other byte
outside `F6Writable`. -/
def Contract {σ} (env : Env σ) : Prop :=
  ∀ (n : Nat) (g : Globals) (p : PosType) (v : UInt16) (g' : Globals)
    (st : Store σ) (P SP : Nat),
    DepthSum p < n → WellFormedLayout g → IsCanonicalPos g p →
    (∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g.pos2card[q]'hq)[dd]'hd).toNat < 64) →
    EStateM.run (recCheckSolvable p) g = .ok v g' →
    st.globals = #[.i32 (BitVec.ofNat 32 SP)] →
    2099400 + 48 * n ≤ SP → SP ≤ P → P + 36 ≤ stackTop →
    stackTop ≤ st.mem.size → st.mem.size < 2 ^ 32 →
    LayoutAt st.mem g → TablesAt st.mem → HashAt st.mem g.hashmap → PosAt st.mem P p →
    ∃ mem' : ByteArray,
      Calls env 6 [.i32 (BitVec.ofNat 32 P)] st ([.i32 (BitVec.ofNat 32 v.toNat)], { st with mem := mem' }) ∧
      mem'.size = st.mem.size ∧ HashAt mem' g'.hashmap ∧
      ∀ a, ¬ F6Writable SP n a → mem'.get! a = st.mem.get! a

end Wasm.Func6Contract
