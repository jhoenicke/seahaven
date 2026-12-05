import Seahaven.Interface
import Seahaven.Solver

open Rules

/-
  The glue between the Rules and the Solver.  The application creates a
  random card shuffle.  When querying the solvability, it sends the cardshuffle
  to the solver (Solver.initcard).  Afterwards it can query multiple positions.  A
  position is defined by its pile depths (number of cards until the first flute
  starts) and the suits of the piled kings.

  A king on a pile is marked with depth 0 (empty pile) and the corresponding
  bit for the suit set in the kingBitmap.

  Solver.solve is called with a vector of 11 elements, the first 10 being the pile
  depths and the last entry is the kingBitmap.
-/

/--
The main correctness property of the Solver.

If the solver is initialized with the correct shuffle and it is given the encoding `pilesKingsFromState s`
of a state reachable from the initial state of that shuffle, then it will give always the right result:
`Solver.NOMOVE` if `s` is not solvable and `Solver.SUCCESS` if `s` is solvable.

The solver can be queried for multiple states and will always answer correctly, provided it was initialized
with the correct shuffle.

We encode two global invariants `inv0` and `inv1`.  Invariant `inv0` must always hold (and is implied by `inv1`).
The invariant `inv1` depends on the shuffle and states that the solver was correctly initialized for this
shuffle.  Calling `Solver.initcard` on an arbitrary state guarantees that `inv1 shuffle` holds.
Calling `Solver.solve` on the `pilesKingsFromState s` encoding of a reachable state `s` preserves
`inv1 shuffle` and returns the correct result.

We don't make any guarantees if the interface is not used correctly.  We assume that the application will
only query valid positions.
-/

def Correctness : Prop :=
  ∃ inv0 : Solver.Globals → Prop,
  ∃ inv1 : Shuffle → Solver.Globals → Prop,
  inv0 Solver.emptyGlobals
  ∧ ∀ shuffle : Shuffle, ∀ g : Solver.Globals,
    (inv1 shuffle g → inv0 g)
    ∧ (inv0 g →
       ∃ g' : Solver.Globals,
       EStateM.run (Solver.initcard shuffle.vector) g = .ok () g' ∧ inv1 shuffle g')
    ∧ (inv1 shuffle g →
       ∀ s : State, isReachable (init shuffle.perm) s →
       ∃ g' : Solver.Globals, ∃ res : UInt8,
        EStateM.run (Solver.solve (pilesKingsFromState s)) g = .ok res g' ∧ inv1 shuffle g'
        ∧ ((res = UInt8.ofNat Solver.NOMOVE ∧ ¬ isSolvable s) ∨ (res = UInt8.ofNat Solver.SUCCESS ∧ isSolvable s)))
