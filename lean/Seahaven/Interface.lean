import Seahaven.Rules

open Rules

/-
  How the application encodes its queries to the solver: the shuffle for
  `initcard` (52 bytes), and a position for `solve` (11 bytes: the ten pile depths
  without the flute, and the bitmap of the suits of the piled kings).  Shared by the
  Lean correctness statement (`SolverCorrectness`) and the wasm one (`WasmCorrectness`).
-/

/-- Compute the pile without the flute card (boundary card is included). -/
def removeFlute (col : Column) :=
  match col with
  | c1 :: rest => if (nextCard c1 = rest.head?) then removeFlute rest else c1 :: rest
  | [] => []

/-- The depth of a pile (without flute) -/
def pileDepth (s : State) (pile : Fin 10) : UInt8 :=
  UInt8.ofNat (List.length (removeFlute (s.tableau pile)))

/-- The kingBit for a single pile: if it is a king pile, it's the bit of the
    suit, otherwise 0. -/
def kingBit (col : Column) : UInt8 :=
  match col with
  | c1 :: _ => if (removeFlute col == []) then 1 <<< UInt8.ofNat (allSuits.idxOf c1.suit) else 0
  | [] => 0

/-- The kingBitmap of the full state. -/
def kingBitmap (s : State) : UInt8 :=
  Fin.foldl 10 (fun (bits : UInt8) pile => bits ||| kingBit (s.tableau pile)) 0

/-- Compute the depths and the kingBitmap of a state as vector. -/
def pilesKingsFromState (s : State) : (Vector UInt8 11) :=
  Vector.ofFn (fun (pile : Fin 11) =>
    if h : (pile : Nat) < 10 then pileDepth s ⟨pile, h⟩ else kingBitmap s)

/-- The interface value of a card (1..52) used for a shuffle. -/
def cardToNat (c : Card) : Nat :=
  13 * (allSuits.idxOf c.suit) + rankToNat c.rank

/-- Compute the Solver.initcard argument for a given shuffle. -/
def Rules.Shuffle.vector (s : Shuffle) :=
  Vector.ofFn (fun i : Fin 52 => UInt8.ofNat (cardToNat (s.perm i)))
