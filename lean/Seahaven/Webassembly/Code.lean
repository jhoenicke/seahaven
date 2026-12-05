import Seahaven.Webassembly.Asm
import Seahaven.Webassembly.Layout

/-!
# The hand-written solver module

One wasm function per function of `Solver.lean`, plus two shared helpers:
* `drain p fk`: the loop `while busyAces ≠ 0 do fk := fk &&& moveAces`, which both `move`
  and `convertFromPilesKings` end with;
* `kingSpace p bitmap`: the inner `for suit` loop that `computeKingSpaces` and
  `computeComponentKingBits` share (the `usedSpace` left over for a king configuration).

Positions are passed as the address `p` of their slot in the arena (`Layout`).  Each local
holds the `toNat` of the Lean variable it implements: `UInt8` arithmetic that can wrap is
masked with `& 255`, and a `UInt8`/`UInt16` shift amount is masked to its modulus.  `Int32`
quantities (`posFromTop`, `cardDepth`, the `usedSpace` of `kingSpace`) are compared signed.

The module has no imports and no globals.  Exports: the memory, `initcard (len)` and
`solve (len)`; both read their query from the input buffer at address 0.
-/

namespace Seahaven.Webassembly.Code
open Wasm Asm Layout

/-! ## Function indices -/

@[asm] def fGetSlot     : Nat := 0
@[asm] def fSetSlot     : Nat := 1
@[asm] def fCleanupPile : Nat := 2
@[asm] def fRemoveFlute : Nat := 3
@[asm] def fMoveAces    : Nat := 4
@[asm] def fDrain       : Nat := 5
@[asm] def fKingSpace   : Nat := 6
@[asm] def fKingSpaces  : Nat := 7
@[asm] def fComponent   : Nat := 8
@[asm] def fGetDest     : Nat := 9
@[asm] def fGetMovable  : Nat := 10
@[asm] def fMove        : Nat := 11
@[asm] def fRecCheck    : Nat := 12
@[asm] def fConvert     : Nat := 13
@[asm] def fSolve       : Nat := 14
@[asm] def fInitcard    : Nat := 15

/-- A function before type indices are assigned. -/
structure FnDef where
  params  : Nat
  results : Nat
  locals  : Nat
  body    : List Instr

/-! ## The memo table -/

/-- `getSlot key` (param `key` = 0; locals `high` 1, `addr` 2, `v` 3). -/
def getSlot : FnDef := ⟨1, 1, 3, [
  lget 0, k 20, shrU, k 1, add, lset 1,
  lget 1, k 0x10001, mul, lget 0, xor_, k 0xFFFFF, and_, k 1, shl, lset 2,
  lget 2, ld16 hashmapAddr, lset 3,
  lget 3, lget 1, xor_, k 0x1ff, and_,
  ifVal [k 0xff] [lget 3, k 9, shrU]
]⟩

/-- `setSlot key value` (params `key` 0, `value` 1; local `high` 2). -/
def setSlot : FnDef := ⟨2, 0, 1, [
  lget 0, k 20, shrU, k 1, add, lset 2,
  lget 2, k 0x10001, mul, lget 0, xor_, k 0xFFFFF, and_, k 1, shl,
  lget 1, k 9, shl, lget 2, k 0x1ff, and_, or_,
  st16 hashmapAddr
]⟩

/-! ## Piles and foundations -/

namespace L1
@[asm] abbrev p := 0
@[asm] abbrev pile := 1
@[asm] abbrev fk := 2
@[asm] abbrev ph := 3
@[asm] abbrev depth := 4
@[asm] abbrev flute := 5
@[asm] abbrev card := 6
@[asm] abbrev suit := 7
@[asm] abbrev prev := 8
@[asm] abbrev row := 9
end L1

open L1 in
/-- `cleanupPile`, up to the test of the depth. -/
def cleanupPre : List Instr := [
  k 0xffff, lset fk,
  lget pile, k 2, shl, ld32 pileHashesAddr, lset ph,
  lget p, lget pile, add, ld8 oDepth, lset depth,
  k 1, lset flute]

open L1 in
/-- The empty pile: one more free pile. -/
def cleanupEmpty : List Instr := [
  lget p, lget p, ld8 oFreePiles, k 1, add, st8 oFreePiles]

open L1 in
/-- The top card, its suit and its predecessor. -/
def cleanupTop : List Instr := [
  lget pile, k 5, mul, lset row,
  lget row, lget depth, add, ld8 (pos2cardAddr - 1), lset card,
  lget card, k 4, shrU, lset suit,
  lget card, k 1, sub, k 255, and_, lset prev]

open L1 in
/-- Merge consecutive same-suit cards below the top into the flute (the loop body). -/
def cleanupMerge : List Instr := [
  lget depth, k 1, leU, brIf 1,
  lget row, lget depth, add, ld8 (pos2cardAddr - 2),
  lget card, k 1, add, k 255, and_, ne, brIf 1,
  lget depth, k 1, sub, lset depth,
  lget p, lget p, ld32 oHash, lget ph, sub, st32 oHash] ++
  inc8 flute ++ inc8 card ++ [br 0]

open L1 in
/-- Extend the flute with predecessors already freed from their piles (the loop body). -/
def cleanupFreed : List Instr := [
  lget p, lget suit, add, ld8 oAces, lget prev, geU, brIf 1,
  lget prev, ld8 card2depthAddr,
  lget p, lget prev, ld8 card2pileAddr, add, ld8 oDepth,
  ltU, brIf 1] ++
  inc8 flute ++ dec8 prev ++ [
  lget p, lget p, ld8 oUsedSpace, k 1, sub, st8 oUsedSpace,
  br 0]

open L1 in
/-- The predecessor is the foundation top: mark the suit busy. -/
def cleanupBusy : List Instr := [
  lget p, lget suit, add, ld8 oAces, lget prev, eq,
  ifThen [
    lget p, lget p, ld8 oBusyAces, k 1, lget suit, k 7, and_, shl, or_, st8 oBusyAces]]

open L1 in
/-- A lone king vacates the pile. -/
def cleanupKingBody : List Instr := [
  lget p, lget p, ld8 oFreePiles, k 1, add, st8 oFreePiles,
  lget p, lget p, ld8 oUsedSpace, lget flute, add, st8 oUsedSpace,
  lget p, lget suit, add, lget p, lget suit, add, ld8 oKings, lget flute, sub, st8 oKings,
  lget p, lget p, ld32 oHash, lget ph, sub, st32 oHash,
  k 0, lset depth,
  k 1, lset flute,
  lget fk, lget suit, k 1, shl, ld16 kingOnPileMapAddr, and_, lset fk]

open L1 in
def cleanupKing : List Instr := [
  lget depth, k 1, eq, lget card, k 15, and_, k 13, eq, and_,
  ifThen cleanupKingBody]

/-- The non-empty pile. -/
def cleanupNonempty : List Instr :=
  cleanupTop ++ [block [loop cleanupMerge], block [loop cleanupFreed]] ++ cleanupBusy ++
    cleanupKing

open L1 in
/-- Store the new depth and flute, return `forcedKings`. -/
def cleanupPost : List Instr := [
  lget p, lget pile, add, lget depth, st8 oDepth,
  lget p, lget pile, add, lget flute, st8 oFlute,
  lget fk]

open L1 in
/-- `cleanupPile p pile` returns `forcedKings`. -/
def cleanupPile : FnDef := ⟨2, 1, 8,
  cleanupPre ++ [lget depth, eqz, ifElse cleanupEmpty cleanupNonempty] ++ cleanupPost⟩

/-- `removeFlute p pile` (params `p` 0, `pile` 1). -/
def removeFlute : FnDef := ⟨2, 1, 0, [
  lget 0, lget 1, add, lget 0, lget 1, add, ld8 oDepth, k 1, sub, st8 oDepth,
  lget 0, lget 0, ld32 oHash, lget 1, k 2, shl, ld32 pileHashesAddr, sub, st32 oHash,
  lget 0, lget 1, call fCleanupPile
]⟩

namespace L2
@[asm] abbrev p := 0
@[asm] abbrev fk := 1
@[asm] abbrev suit := 2
@[asm] abbrev card := 3
@[asm] abbrev found := 4
@[asm] abbrev pile := 5
@[asm] abbrev cd := 6
end L2

open L2 in
/-- `moveAces`, up to the walk: the suit and its first card above the foundation. -/
def maPre : List Instr := [
  k 0xffff, lset fk,
  lget p, ld8 oBusyAces, ctz, lset suit,
  lget p, lget suit, add, ld8 oAces, k 1, add, k 255, and_, lset card,
  k 0, lset found]

open L2 in
/-- The card is on top of its pile: onto the foundation, and `removeFlute`. -/
def maOnTop : List Instr := [
  lget p, lget suit, add, lget card, st8 oAces,
  lget fk, lget p, lget pile, call fRemoveFlute, and_, lset fk,
  k 0, lset found] ++ inc8 card

open L2 in
/-- The walk over the suit (the loop body). -/
def maWalk : List Instr := [
  lget card, k 15, and_, k 13, gtU, brIf 1,
  lget card, ld8 card2pileAddr, lset pile,
  lget card, ld8 card2depthAddr, k 1, add, lget p, lget pile, add, ld8 oDepth, sub, lset cd,
  lget cd, k 0, gtS,
  ifElse (inc8 found ++ inc8 card) [
    lget cd, eqz,
    ifElse maOnTop [br 3]],
  br 0]

open L2 in
/-- After the walk: the foundation top, the freed space, a completed suit, the busy bit. -/
def maPost : List Instr := [
  lget card, k 1, sub, k 255, and_, lset card,
  lget p, lget p, ld8 oUsedSpace, lget found, sub, st8 oUsedSpace,
  lget p, lget suit, add, lget card, st8 oAces,
  lget card, k 15, and_, k 13, eq,
  ifThen [lget p, lget suit, add, lget card, st8 oKings],
  lget p, lget p, ld8 oBusyAces, k 1, lget suit, k 7, and_, shl, sub, st8 oBusyAces,
  lget fk]

/-- `moveAces p`: `busyAces` must be non-zero (`i32.ctz` agrees with `Solver.ctz` there). -/
def moveAces : FnDef := ⟨1, 1, 6, maPre ++ [block [loop maWalk]] ++ maPost⟩

/-- The loop body of `drain`. -/
def drainLoop : List Instr := [
  lget 0, ld8 oBusyAces, eqz, brIf 1,
  lget 1, lget 0, call fMoveAces, and_, lset 1,
  br 0]

/-- `drain p fk`: `while busyAces ≠ 0 do fk := fk &&& moveAces p`; returns `fk`. -/
def drain : FnDef := ⟨2, 1, 0, [block [loop drainLoop], lget 1]⟩

/-! ## King configurations -/

namespace L3
@[asm] abbrev p := 0
@[asm] abbrev bm := 1
@[asm] abbrev us := 2
@[asm] abbrev suit := 3
@[asm] abbrev v := 4
end L3

open L3 in
/-- One suit of `kingSpace` (the loop body). -/
def ksSuit : List Instr := [
  lget bm, k 1, lget suit, shl, and_, eqz,
  ifThen [
    lget p, lget suit, add, ld8 oKings, k 15, and_, lset v,
    lget us, k 13, lget v, sub, k 0, lget v, k 13, leU, select, sub, lset us],
  lget suit, k 1, add, ltee suit, k 4, ltU, brIf 0]

open L3 in
/-- `kingSpace p bitmap`: `usedSpace` minus `13 - VALUE kings[s]` (`Nat` subtraction) for
each suit `s` not in `bitmap`, as an `Int32`. -/
def kingSpace : FnDef := ⟨2, 1, 3, [
  lget p, ld8 oUsedSpace, lset us,
  k 0, lset suit,
  loop ksSuit, lget us]⟩

namespace L4
@[asm] abbrev p := 0
@[asm] abbrev shift := 1
@[asm] abbrev n := 2
@[asm] abbrev i := 3
@[asm] abbrev us := 4
@[asm] abbrev bit := 5
end L4

open L4 in
/-- The bit-setting loop: `possibleKings[4 - us] |= bit` while `us ≤ 4` (the loop body). -/
def cksBits : List Instr := [
  lget us, k 4, gtS, brIf 1,
  lget p, k 4, lget us, sub, add,
  lget p, k 4, lget us, sub, add, ld8 oKingInfo, lget bit, or_, st8 oKingInfo,
  lget us, k 1, add, lset us,
  br 0]

open L4 in
/-- One king configuration (the outer loop body). -/
def cksOuter : List Instr := [
  lget i, lget n, geU, brIf 1,
  lget p, lget shift, lget i, add, k 255, and_, ld8 grlex2bitsAddr, call fKingSpace, lset us,
  k 1, lget i, k 7, and_, shl, lset bit,
  block [loop cksBits],
  lget i, k 1, add, lset i,
  br 0]

open L4 in
/-- `computeKingSpaces p shiftValue numBits` writes `possibleKings` to `p + 36 ..< p + 42`. -/
def computeKingSpaces : FnDef := ⟨3, 0, 3, [
  lget p, k 0, st32 oKingInfo,
  lget p, k 0, st16 (oKingInfo + 4),
  k 0, lset i,
  block [loop cksOuter]]⟩

namespace L5
@[asm] abbrev p := 0
@[asm] abbrev e := 1
@[asm] abbrev ci := 2
@[asm] abbrev n := 3
@[asm] abbrev i := 4
@[asm] abbrev res := 5
@[asm] abbrev shift := 6
end L5

open L5 in
/-- One configuration of the component (the loop body). -/
def compLoop : List Instr := [
  lget i, lget n, geU, brIf 1,
  lget p, lget shift, lget i, add, k 255, and_, ld8 grlex2bitsAddr, call fKingSpace,
  k 4, leS,
  ifThen [lget res, k 1, lget i, k 15, and_, shl, or_, lset res],
  lget i, k 1, add, lset i,
  br 0]

open L5 in
/-- `freePiles ∈ 1..3`: the block's configurations and the table entry. -/
def compThen : List Instr := [
  lget e, k 1, sub, k 3, mul, lset ci,
  lget ci, ld8 closureInfosAddr, lset shift,
  lget ci, ld8 (closureInfosAddr + 1), lset n,
  k 0, lset res,
  k 0, lset i,
  block [loop compLoop],
  lget ci, ld8 (closureInfosAddr + 2), lget res, add, ld8 componentTableAddr]

open L5 in
/-- `computeComponentKingBits p`. -/
def component : FnDef := ⟨1, 1, 6, [
  lget p, ld8 oFreePiles, lset e,
  lget e, k 1, geU, lget e, k 3, leU, and_,
  ifVal compThen [k 0]]⟩

/-! ## Moves -/

namespace L6
@[asm] abbrev p := 0
@[asm] abbrev pile := 1
@[asm] abbrev card := 2
@[asm] abbrev suit := 3
@[asm] abbrev to := 4
@[asm] abbrev pft := 5
end L6

open L6 in
/-- `getDestination`, up to the king test: the top card and its suit. -/
def gdPre : List Instr := [
  lget pile, k 5, mul, lget p, lget pile, add, ld8 oDepth, k 1, sub, k 255, and_, add,
  ld8 pos2cardAddr, lset card,
  lget card, k 4, shrU, lset suit,
  lget card, lget p, lget suit, add, ld8 oKings, eq]

open L6 in
/-- The walk to the next card above, until one is free in another pile (the loop body). -/
def gdWalk : List Instr := inc8 card ++ [
  lget card, ld8 card2pileAddr, lset to,
  lget p, lget to, add, ld8 oDepth, lget card, ld8 card2depthAddr, sub, lset pft,
  lget pft, k 0, leS, brIf 0]

open L6 in
/-- `getDestination p pile`: `pileDepth[pile]` must be non-zero. -/
def getDestination : FnDef := ⟨2, 1, 4, gdPre ++ [
  ifThen [lget suit, k 10, add, ret],
  loop gdWalk,
  lget to, k 14, lget pft, k 1, eq, select]⟩

namespace L7
@[asm] abbrev p := 0
@[asm] abbrev shift := 1
@[asm] abbrev fl := 2
@[asm] abbrev to := 3
@[asm] abbrev kop := 4
end L7

open L7 in
/-- `getMovable p shiftValue fluteLen toPile`, reading `possibleKings` at `p + 36`. -/
def getMovable : FnDef := ⟨4, 1, 1, [
  lget fl, k 5, gtU,
  ifThen [k 0, ret],
  lget to, k 10, ltU,
  ifThen [lget p, lget fl, k 1, sub, k 255, and_, add, ld8 oKingInfo, ret],
  lget to, k 14, ltU,
  ifThen [
    lget to, k 10, sub, k 1, shl, ld16 kingOnPileMapAddr, lget shift, k 15, and_, shrU,
    lset kop,
    lget p, lget fl, add, ld8 oKingInfo,
    lget p, lget fl, k 1, sub, k 255, and_, add, ld8 oKingInfo, lget kop, and_,
    or_, ret],
  lget p, lget fl, add, ld8 oKingInfo
]⟩

namespace L8
@[asm] abbrev p := 0
@[asm] abbrev pile := 1
@[asm] abbrev to := 2
@[asm] abbrev fl := 3
end L8

open L8 in
/-- The destination update of `move` (`moveDestPre`): flute, king stack or extra cells. -/
def moveDest : List Instr := [
  lget p, lget pile, add, ld8 oFlute, lset fl,
  lget to, k 10, ltU,
  ifElse [
    lget p, lget to, add, lget p, lget to, add, ld8 oFlute, lget fl, add, st8 oFlute]
  [
    lget to, k 14, ltU,
    ifThen [
      lget p, lget to, k 10, sub, add,
      lget p, lget to, k 10, sub, add, ld8 oKings, lget fl, sub, st8 oKings],
    lget p, lget p, ld8 oUsedSpace, lget fl, add, st8 oUsedSpace]]

open L8 in
/-- `move p pile toPile`: the destination update, `removeFlute`, then `drain`. -/
def move : FnDef := ⟨3, 1, 1,
  moveDest ++ [lget p, lget p, lget pile, call fRemoveFlute, call fDrain]⟩

/-! ## The search -/

namespace L9
@[asm] abbrev p := 0
@[asm] abbrev hsh := 1
@[asm] abbrev ci := 2
@[asm] abbrev shift := 3
@[asm] abbrev allk := 4
@[asm] abbrev comp := 5
@[asm] abbrev sol := 6
@[asm] abbrev pile := 7
@[asm] abbrev fl := 8
@[asm] abbrev to := 9
@[asm] abbrev mov := 10
@[asm] abbrev fk := 11
@[asm] abbrev child := 12
@[asm] abbrev nci := 13
@[asm] abbrev cs := 14
@[asm] abbrev mv := 15
@[asm] abbrev cached := 16
end L9

open L9 in
/-- `recCheck`, up to the memo lookup: `hash == 0` answers 1, a memo hit its value. -/
def rcEntry : List Instr := [
  lget p, ld32 oHash, ltee hsh, eqz,
  ifThen [k 1, ret],
  lget p, ld8 oFreePiles, k 3, mul, lset ci,
  lget ci, ld8 closureInfosAddr, lset shift,
  lget hsh, call fGetSlot, ltee cached, k 0xff, ne,
  ifThen [lget cached, ret]]

open L9 in
/-- The search's prologue: king spaces, component, and the loop's locals. -/
def rcPre : List Instr := [
  lget p, lget shift, lget ci, ld8 (closureInfosAddr + 1), call fKingSpaces,
  lget p, ld8 oKingInfo, lset allk,
  lget p, call fComponent, lset comp,
  k 0, lset sol,
  lget p, k slotSize, add, lset child,
  k 0, lset pile]

open L9 in
/-- One pile, up to the test whether its move brings anything new (`br 0`: next pile).
Before the destination is computed, a pre-test skips the pile when even
`possibleKings[fl - 1]`, which contains every answer `getMovable` can give, adds nothing
to `sol` (and when the flute is longer than five cards, which `getMovable` answers with 0). -/
def rcTest : List Instr := [
  lget p, lget pile, add, ld8 oDepth, eqz, brIf 0,
  lget p, lget pile, add, ld8 oFlute, lset fl,
  lget fl, k 5, gtU, brIf 0,
  lget p, lget fl, add, ld8 (oKingInfo - 1), lget sol, k 0xFFFFFFFF, xor_, and_, eqz, brIf 0,
  lget p, lget pile, call fGetDest, lset to,
  lget p, lget shift, lget fl, lget to, call fGetMovable, lset mov,
  lget mov, lget sol, k 0xFFFFFFFF, xor_, and_, eqz, brIf 0]

open L9 in
/-- The move and the recursive call; `br 2` leaves the pile loop when all is solvable. -/
def rcRec : List Instr := [
  lget child, lget p, k 36, memCopy,
  lget child, lget pile, lget to, call fMove, lset fk,
  lget child, ld8 oFreePiles, k 3, mul, lset nci,
  lget child, call fRecCheck, lset cs,
  lget cs, lget fk, lget nci, ld8 closureInfosAddr, k 15, and_, shrU, and_, lset cs,
  lget mov,
  lget nci, ld8 (closureInfosAddr + 2), lget cs, add, k 1, shl, ld16 subsetTableAddr,
  lget shift, k 15, and_, shrU, and_, lset mv,
  lget mv, lget comp, and_,
  ifThen [lget mv, lget comp, or_, lset mv],
  lget sol, lget mv, or_, lset sol,
  lget sol, lget allk, eq, brIf 2]

open L9 in
/-- The pile loop's body. -/
def rcLoop : List Instr := [
  block (rcTest ++ rcRec),
  lget pile, k 1, add, ltee pile, k 10, ltU, brIf 0]

open L9 in
/-- The memo write and the answer. -/
def rcPost : List Instr := [lget hsh, lget sol, call fSetSlot, lget sol]

/-- `recCheckSolvable p`.  The child position is built at `p + 48`. -/
def recCheck : FnDef := ⟨1, 1, 16, rcEntry ++ rcPre ++ [block [loop rcLoop]] ++ rcPost⟩

namespace L10
@[asm] abbrev p := 0
@[asm] abbrev fk := 1
@[asm] abbrev i := 2
@[asm] abbrev d := 3
@[asm] abbrev suit := 4
@[asm] abbrev card := 5
@[asm] abbrev ace := 6
end L10

open L10 in
/-- `convert`'s prologue: the scalar fields and the counters. -/
def cvInit : List Instr := [
  k 0xffff, lset fk,
  lget p, k 0, st8 oBusyAces,
  lget p, k 52, st8 oUsedSpace,
  lget p, k 0, st8 oFreePiles,
  lget p, k 0, st32 oHash,
  k 0, lset i]

open L10 in
/-- One pile of the depth loop. -/
def cvDepth : List Instr := [
  lget i, ld8 inputAddr, lset d,
  lget p, lget i, add, lget d, st8 oDepth,
  lget p, lget i, add, k 1, st8 oFlute,
  lget p, lget p, ld8 oUsedSpace, lget d, sub, st8 oUsedSpace,
  lget p, lget p, ld32 oHash, lget i, k 2, shl, ld32 pileHashesAddr, lget d, mul, add,
  st32 oHash,
  lget i, k 1, add, ltee i, k 10, ltU, brIf 0]

open L10 in
/-- The foundation walk: up from the ace while the cards are free. -/
def cvAce : List Instr := [
  lget ace, lget card, gtU, brIf 1,
  lget ace, ld8 card2depthAddr, lget p, lget ace, ld8 card2pileAddr, add, ld8 oDepth,
  ltU, brIf 1] ++ inc8 ace ++ [br 0]

open L10 in
/-- The king walk: down from the king while the cards are free. -/
def cvKing : List Instr := [
  lget card, ld8 card2depthAddr, lget p, lget card, ld8 card2pileAddr, add, ld8 oDepth,
  ltU, brIf 1] ++ dec8 card ++ [br 0]

open L10 in
/-- One suit: the foundation top and the king frontier. -/
def cvSuit : List Instr := [
  lget suit, k 4, shl, k 13, add, lset card,
  lget suit, k 4, shl, k 1, add, lset ace,
  block [loop cvAce]] ++
  dec8 ace ++ [
  lget p, lget suit, add, lget ace, st8 oAces,
  lget p, lget p, ld8 oUsedSpace, lget ace, k 15, and_, sub, st8 oUsedSpace,
  lget ace, lget card, ltU,
  ifThen [block [loop cvKing]],
  lget p, lget suit, add, lget card, st8 oKings,
  lget suit, k 1, add, ltee suit, k 4, ltU, brIf 0]

open L10 in
/-- One pile of the cleanup loop. -/
def cvClean : List Instr := [
  lget fk, lget p, lget i, call fCleanupPile, and_, lset fk,
  lget i, k 1, add, ltee i, k 10, ltU, brIf 0]

open L10 in
/-- `convertFromPilesKings p`, reading the 11 query bytes at address 0. -/
def convert : FnDef := ⟨1, 1, 6, cvInit ++ [
  loop cvDepth,
  k 0, lset suit,
  loop cvSuit,
  k 0, lset i,
  loop cvClean,
  lget p, lget fk, call fDrain]⟩

/-! ## Exports -/

namespace L11
@[asm] abbrev len := 0
@[asm] abbrev fk := 1
@[asm] abbrev ci := 2
@[asm] abbrev kb := 3
@[asm] abbrev sol := 4
end L11

open L11 in
/-- `solve len`: 255 unless `len = 11`; otherwise 0 (SUCCESS) or 2 (NOMOVE). -/
def solve : FnDef := ⟨1, 1, 4, [
  lget len, k 11, ne,
  ifThen [k 255, ret],
  k arenaAddr, call fConvert, lset fk,
  k arenaAddr, ld32 oHash, eqz,
  ifThen [k 0, ret],
  k 0, ld8 (inputAddr + 10), k 15, xor_, ld8 bits2grlexAddr, lset kb,
  k arenaAddr, ld8 oFreePiles, k 3, mul, lset ci,
  k arenaAddr, call fRecCheck, lget fk, lget ci, ld8 closureInfosAddr, k 15, and_, shrU,
  and_, lset sol,
  k 0, k 2,
  lget ci, ld8 (closureInfosAddr + 2), lget sol, add, k 1, shl, ld16 subsetTableAddr,
  k 1, lget kb, k 15, and_, shl, and_,
  select
]⟩

namespace L12
@[asm] abbrev len := 0
@[asm] abbrev i := 1
@[asm] abbrev ci := 2
@[asm] abbrev suit := 3
@[asm] abbrev card := 4
end L12

open L12 in
/-- One card of the deal. -/
def icCard : List Instr := [
  lget i, ld8 inputAddr, lset ci,
  lget ci, k 1, sub, k 255, and_, k 13, divU, lset suit,
  lget suit, k 4, shl, lget ci, k 13, lget suit, mul, sub, add, k 255, and_, lset card,
  lget card, lget i, k 10, remU, st8 card2pileAddr,
  lget card, lget i, k 10, divU, st8 card2depthAddr,
  lget i, k 50, ltU,
  ifThen [
    lget i, k 10, remU, k 5, mul, lget i, k 10, divU, add, lget card, st8 pos2cardAddr],
  lget i, k 1, add, ltee i, k 52, ltU, brIf 0]

open L12 in
/-- `initcard len`: 1 unless `len = 52`; otherwise clears the memo table, fills the deal
arrays and returns 0. -/
def initcard : FnDef := ⟨1, 1, 4, [
  lget len, k 52, ne,
  ifThen [k 1, ret],
  k hashmapAddr, k 0, k hashmapBytes, memFill,
  k 0, lset i,
  loop icCard,
  k 0
]⟩

/-! ## The module -/

/-- All functions, in index order. -/
def fnDefs : List FnDef := [
  getSlot, setSlot, cleanupPile, removeFlute, moveAces, drain, kingSpace,
  computeKingSpaces, component, getDestination, getMovable, move, recCheck, convert,
  solve, initcard]

def FnDef.type (f : FnDef) : FuncType :=
  ⟨List.replicate f.params .i32, List.replicate f.results .i32⟩

/-- The distinct function types, in order of first use. -/
def types : List FuncType :=
  fnDefs.foldl (fun ts f => if ts.contains f.type then ts else ts ++ [f.type]) []

def FnDef.toFunc (f : FnDef) : Func :=
  { typeIdx := types.idxOf f.type, locals := List.replicate f.locals .i32, body := f.body }

def solverModule : Module := {
  types
  imports := []
  funcs := fnDefs.map FnDef.toFunc
  mems := [⟨memPages, some memPages⟩]
  globals := []
  exports := [⟨"memory", .mem 0⟩, ⟨"initcard", .func fInitcard⟩, ⟨"solve", .func fSolve⟩]
  datas := Layout.datas
}

end Seahaven.Webassembly.Code
