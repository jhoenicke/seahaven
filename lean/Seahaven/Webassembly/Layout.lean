import Wasm.Syntax
import Seahaven.Webassembly.AsmAttr
import Seahaven.Solver

/-!
# Memory layout of the hand-written solver module

All data lives at fixed addresses in one memory of 33 pages, which never grows.  The
addresses of the tables and the solver's globals are the ones the emscripten build used, so
the layout relations proved for it carry over.

| address   | size    | content |
|-----------|---------|---------|
| 0         | 64      | input buffer (the worker glue writes the query here) |
| 1024      | 16      | `bits2grlex` |
| 1040      | 33      | `closureInfos` (shiftValue, numBits, offset) |
| 1088      | 200     | `subsetTable` (u16) |
| 1296      | 40      | `pileHashes` (u32) |
| 1336      | 8       | `kingOnPileMap` (u16) |
| 1344      | 16      | `grlex2bits` |
| 1360      | 100     | `componentTable` |
| 1472      | 2 MiB   | hashmap (u16 entries) |
| 2098624   | 64      | `card2pile` |
| 2098688   | 64      | `card2depth` |
| 2098752   | 50      | `pos2card` (index pile·5 + depth) |
| 2098816   | 52 · 48 | position arena |

A position slot in the arena is 48 bytes: the `PosType` in bytes 0–35 (hash@0 u32,
pileDepth@4, pileFlute@14, aces@24, kings@28, usedSpace@32, freePiles@33, busyAces@34), the
`possibleKings` of its `KingInfo` in bytes 36–41.  `solve` converts into slot 0, and
`recCheck p` builds each child at `p + 48`.  `DepthSum` is at most 50 and drops with each
level, so 52 slots suffice.
-/

namespace Seahaven.Webassembly.Layout

@[asm] def inputAddr          : Nat := 0
@[asm] def inputSize          : Nat := 64
@[asm] def bits2grlexAddr     : Nat := 1024
@[asm] def closureInfosAddr   : Nat := 1040
@[asm] def subsetTableAddr    : Nat := 1088
@[asm] def pileHashesAddr     : Nat := 1296
@[asm] def kingOnPileMapAddr  : Nat := 1336
@[asm] def grlex2bitsAddr     : Nat := 1344
@[asm] def componentTableAddr : Nat := 1360
@[asm] def hashmapAddr        : Nat := 1472
@[asm] def hashmapBytes       : Nat := 2 * Solver.BIG_HASH_SIZE
@[asm] def card2pileAddr      : Nat := 2098624
@[asm] def card2depthAddr     : Nat := 2098688
@[asm] def pos2cardAddr       : Nat := 2098752
@[asm] def arenaAddr          : Nat := 2098816
@[asm] def slotSize           : Nat := 48
@[asm] def arenaSlots         : Nat := 52
@[asm] def arenaEnd           : Nat := arenaAddr + slotSize * arenaSlots
@[asm] def memPages           : Nat := 33

/-! Offsets of the fields inside a position slot. -/
@[asm] def oHash      : Nat := 0
@[asm] def oDepth     : Nat := 4
@[asm] def oFlute     : Nat := 14
@[asm] def oAces      : Nat := 24
@[asm] def oKings     : Nat := 28
@[asm] def oUsedSpace : Nat := 32
@[asm] def oFreePiles : Nat := 33
@[asm] def oBusyAces  : Nat := 34
@[asm] def oKingInfo  : Nat := 36

def le16 (v : UInt16) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8]
def le32 (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

/-- The constant tables of `Solver.lean`, as data segments. -/
def datas : List Wasm.Data := [
  ⟨bits2grlexAddr, Solver.bits2grlex.toList⟩,
  ⟨closureInfosAddr, Solver.closureInfos.toList.flatMap
    fun c => [c.shiftValue, c.numBits, c.offset]⟩,
  ⟨subsetTableAddr, Solver.subsetTable.toList.flatMap le16⟩,
  ⟨pileHashesAddr, Solver.pileHashes.toList.flatMap le32⟩,
  ⟨kingOnPileMapAddr, Solver.kingOnPileMap.toList.flatMap le16⟩,
  ⟨grlex2bitsAddr, Solver.grlex2bits.toList⟩,
  ⟨componentTableAddr, Solver.componentTable.toList⟩
]

end Seahaven.Webassembly.Layout
