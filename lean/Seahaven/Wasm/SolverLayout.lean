import Wasm.Exec
import Seahaven.Solver

/-!
# Where the solver's state lives in the wasm linear memory

The addresses were read off `static/solver.wasm` (sha256 `6d4a5246…6e78`):
the globals from `initcard` (func 9) and `SolverCleanupPile` (func 2), the
constant tables by locating their encodings in the data segments.

| range                 | contents                                   |
|-----------------------|--------------------------------------------|
| 1024 – 1039           | `bits2grlex`                               |
| 1040 – 1072           | `closureInfos` (3 bytes each)              |
| 1088 – 1287           | `subsetTable` (u16)                        |
| 1296 – 1335           | `pileHashes` (u32)                         |
| 1336 – 1343           | `kingOnPileMap` (u16)                      |
| 1344 – 1359           | `grlex2bits`                               |
| 1360 – 1459           | `componentTable`                           |
| 1460                  | allocator: sbrk break pointer              |
| 1472 – 2098623        | `hashmap` (u16 × 2²⁰)                      |
| 2098624 – 2098687     | `card2pile`                                |
| 2098688 – 2098751     | `card2depth`                               |
| 2098752 – 2098801     | `pos2card` (`[pile][depth]` at `5*pile+depth`) |
| 2098804, 2098808      | `hit`, `miss` (u32)                        |
| 2098812               | libc `errno`                               |
| 2098816 – ~2099312    | allocator state                            |
| … – 2164848           | shadow stack (global 0), grows down        |
| 2164848 –             | heap                                       |

A `SolverPosType` is 36 bytes: `hash`@0 (u32), `pileDepth`@4, `pileFlute`@14,
`aces`@24, `kings`@28, `usedSpace`@32, `freePiles`@33, `busyAces`@34.
-/

namespace Wasm.SolverLayout

open Solver

def bits2grlexAddr     : Nat := 1024
def closureInfosAddr   : Nat := 1040
def subsetTableAddr    : Nat := 1088
def pileHashesAddr     : Nat := 1296
def kingOnPileMapAddr  : Nat := 1336
def grlex2bitsAddr     : Nat := 1344
def componentTableAddr : Nat := 1360
def hashmapAddr        : Nat := 1472
def card2pileAddr      : Nat := 2098624
def card2depthAddr     : Nat := 2098688
def pos2cardAddr       : Nat := 2098752
def hitAddr            : Nat := 2098804
def missAddr           : Nat := 2098808
def stackTop           : Nat := 2164848

def u8  (mem : ByteArray) (a : Nat) : Nat := readLE mem a 1
def u16 (mem : ByteArray) (a : Nat) : Nat := readLE mem a 2
def u32 (mem : ByteArray) (a : Nat) : Nat := readLE mem a 4

/-- The constant tables hold the values of the Lean definitions. -/
structure TablesAt (mem : ByteArray) : Prop where
  bits2grlex : ∀ i (h : i < 16), u8 mem (bits2grlexAddr + i) = bits2grlex[i].toNat
  grlex2bits : ∀ i (h : i < 16), u8 mem (grlex2bitsAddr + i) = grlex2bits[i].toNat
  closureInfos : ∀ i (h : i < 11),
    u8 mem (closureInfosAddr + 3 * i) = closureInfos[i].shiftValue.toNat ∧
    u8 mem (closureInfosAddr + 3 * i + 1) = closureInfos[i].numBits.toNat ∧
    u8 mem (closureInfosAddr + 3 * i + 2) = closureInfos[i].offset.toNat
  subsetTable : ∀ i (h : i < 100), u16 mem (subsetTableAddr + 2 * i) = subsetTable[i].toNat
  pileHashes : ∀ i (h : i < 10), u32 mem (pileHashesAddr + 4 * i) = pileHashes[i].toNat
  kingOnPileMap : ∀ i (h : i < 4), u16 mem (kingOnPileMapAddr + 2 * i) = kingOnPileMap[i].toNat
  componentTable : ∀ i (h : i < 100), u8 mem (componentTableAddr + i) = componentTable[i].toNat

/-- The solver's global variables hold the Lean `Globals`. -/
structure GlobalsAt (mem : ByteArray) (g : Globals) : Prop where
  size       : stackTop ≤ mem.size
  pos2card   : ∀ p d (hp : p < 10) (hd : d < 5),
                 u8 mem (pos2cardAddr + 5 * p + d) = g.pos2card[p][d].toNat
  card2pile  : ∀ c (h : c < 64), u8 mem (card2pileAddr + c) = g.card2pile[c].toNat
  card2depth : ∀ c (h : c < 64), u8 mem (card2depthAddr + c) = g.card2depth[c].toNat
  hashmap    : ∀ i (h : i < BIG_HASH_SIZE), u16 mem (hashmapAddr + 2 * i) = g.hashmap[i].toNat
  hit        : u32 mem hitAddr = g.hit.toNat
  miss       : u32 mem missAddr = g.miss.toNat

/-- The deal arrays of the globals (what `cleanupPile` and the conversion read);
`GlobalsAt` without the hash table and the statistics counters `hit`/`miss`. -/
structure LayoutAt (mem : ByteArray) (g : Globals) : Prop where
  size       : stackTop ≤ mem.size
  pos2card   : ∀ p d (hp : p < 10) (hd : d < 5),
                 u8 mem (pos2cardAddr + 5 * p + d) = g.pos2card[p][d].toNat
  card2pile  : ∀ c (h : c < 64), u8 mem (card2pileAddr + c) = g.card2pile[c].toNat
  card2depth : ∀ c (h : c < 64), u8 mem (card2depthAddr + c) = g.card2depth[c].toNat

theorem GlobalsAt.layout {mem : ByteArray} {g : Globals} (h : GlobalsAt mem g) : LayoutAt mem g :=
  ⟨h.size, h.pos2card, h.card2pile, h.card2depth⟩

/-- A `SolverPosType` at address `p` holds the Lean `PosType`. -/
structure PosAt (mem : ByteArray) (p : Nat) (game : PosType) : Prop where
  hash      : u32 mem p = game.hash.toNat
  pileDepth : ∀ i (h : i < 10), u8 mem (p + 4 + i) = game.pileDepth[i].toNat
  pileFlute : ∀ i (h : i < 10), u8 mem (p + 14 + i) = game.pileFlute[i].toNat
  aces      : ∀ i (h : i < 4), u8 mem (p + 24 + i) = game.aces[i].toNat
  kings     : ∀ i (h : i < 4), u8 mem (p + 28 + i) = game.kings[i].toNat
  usedSpace : u8 mem (p + 32) = game.usedSpace.toNat
  freePiles : u8 mem (p + 33) = game.freePiles.toNat
  busyAces  : u8 mem (p + 34) = game.busyAces.toNat

end Wasm.SolverLayout
