import Wasm.Step
import Seahaven.Solver
import Seahaven.Webassembly.Layout

/-!
# How the wasm memory holds the Lean solver state

The relations between the linear memory of the hand-written module and the Lean model
(`Solver.lean`), for the addresses of `Layout`:
* `TablesAt mem`: the constant tables;
* `LayoutAt mem g`: the deal arrays of the globals `g` (what the search reads), and the
  memory size;
* `GlobalsAt mem g`: `LayoutAt` plus the memo table;
* `PosAt mem p game`: the 36-byte position at address `p` holds `game`.

Then the field-by-field lemmas: reading a field (`PosAt.get_*`), writing one
(`PosAt.set_*`), and keeping a relation over writes elsewhere (`*.congr`).
-/

namespace Seahaven.Webassembly

open Wasm Solver Layout

/-- The memory size: 33 pages, fixed. -/
def memBytes : Nat := memPages * 65536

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

/-- The deal arrays of the globals, and the memory size. -/
structure LayoutAt (mem : ByteArray) (g : Globals) : Prop where
  size       : mem.size = memBytes
  pos2card   : ∀ p d (hp : p < 10) (hd : d < 5),
                 u8 mem (pos2cardAddr + 5 * p + d) = g.pos2card[p][d].toNat
  card2pile  : ∀ c (h : c < 64), u8 mem (card2pileAddr + c) = g.card2pile[c].toNat
  card2depth : ∀ c (h : c < 64), u8 mem (card2depthAddr + c) = g.card2depth[c].toNat

/-- `LayoutAt` plus the memo table (the statistics counters `hit`/`miss` are not kept). -/
structure GlobalsAt (mem : ByteArray) (g : Globals) : Prop extends LayoutAt mem g where
  hashmap    : ∀ i (h : i < BIG_HASH_SIZE), u16 mem (hashmapAddr + 2 * i) = g.hashmap[i].toNat

/-- The 36 bytes at `p` hold the position `game`. -/
structure PosAt (mem : ByteArray) (p : Nat) (game : PosType) : Prop where
  hash      : u32 mem p = game.hash.toNat
  pileDepth : ∀ i (h : i < 10), u8 mem (p + 4 + i) = game.pileDepth[i].toNat
  pileFlute : ∀ i (h : i < 10), u8 mem (p + 14 + i) = game.pileFlute[i].toNat
  aces      : ∀ i (h : i < 4), u8 mem (p + 24 + i) = game.aces[i].toNat
  kings     : ∀ i (h : i < 4), u8 mem (p + 28 + i) = game.kings[i].toNat
  usedSpace : u8 mem (p + 32) = game.usedSpace.toNat
  freePiles : u8 mem (p + 33) = game.freePiles.toNat
  busyAces  : u8 mem (p + 34) = game.busyAces.toNat

/-! ## Bytes -/

theorem u8_congr {M M' : ByteArray} {a : Nat} (h : M'.get! a = M.get! a) : u8 M' a = u8 M a := by
  simp [u8, h]

theorem u8_set_ne {M : ByteArray} {a b : Nat} {v : UInt8} (h : a ≠ b) :
    u8 (M.set! a v) b = u8 M b := by
  simp [u8, ByteArray.get!_set!_ne _ _ _ _ h]

theorem u8_set_same {M : ByteArray} {a : Nat} {v : UInt8} (h : a < M.size) :
    u8 (M.set! a v) a = v.toNat := by
  simp [u8, ByteArray.get!_set!_same _ _ _ h]

theorem u32_set_out {M : ByteArray} {a b : Nat} {v : UInt8} (h : a < b ∨ b + 4 ≤ a) :
    u32 (M.set! a v) b = u32 M b := by
  simp only [u32]; exact readLE_set!_out h

theorem get!_of_u8 {mem : ByteArray} {a : Nat} {v : UInt8} (h : u8 mem a = v.toNat) :
    mem.get! a = v := by
  simp only [u8, readLE_one] at h; exact UInt8.toNat_inj.1 h

/-! ## Keeping a relation over writes elsewhere -/

theorem TablesAt.congr {M M' : ByteArray} (h : TablesAt M)
    (hc : ∀ a, a < hashmapAddr → M'.get! a = M.get! a) : TablesAt M' where
  bits2grlex i hi := by
    rw [u8_congr (hc _ (by simp [bits2grlexAddr, hashmapAddr]; omega))]; exact h.bits2grlex i hi
  grlex2bits i hi := by
    rw [u8_congr (hc _ (by simp [grlex2bitsAddr, hashmapAddr]; omega))]; exact h.grlex2bits i hi
  closureInfos i hi := by
    rw [u8_congr (hc _ (by simp [closureInfosAddr, hashmapAddr]; omega)),
      u8_congr (hc _ (by simp [closureInfosAddr, hashmapAddr]; omega)),
      u8_congr (hc _ (by simp [closureInfosAddr, hashmapAddr]; omega))]
    exact h.closureInfos i hi
  subsetTable i hi := by
    rw [show u16 M' (subsetTableAddr + 2 * i) = u16 M (subsetTableAddr + 2 * i) from
      readLE_congr (fun j hj => hc _ (by simp [subsetTableAddr, hashmapAddr]; omega))]
    exact h.subsetTable i hi
  pileHashes i hi := by
    rw [show u32 M' (pileHashesAddr + 4 * i) = u32 M (pileHashesAddr + 4 * i) from
      readLE_congr (fun j hj => hc _ (by simp [pileHashesAddr, hashmapAddr]; omega))]
    exact h.pileHashes i hi
  kingOnPileMap i hi := by
    rw [show u16 M' (kingOnPileMapAddr + 2 * i) = u16 M (kingOnPileMapAddr + 2 * i) from
      readLE_congr (fun j hj => hc _ (by simp [kingOnPileMapAddr, hashmapAddr]; omega))]
    exact h.kingOnPileMap i hi
  componentTable i hi := by
    rw [u8_congr (hc _ (by simp [componentTableAddr, hashmapAddr]; omega))]
    exact h.componentTable i hi

theorem LayoutAt.congr {M M' : ByteArray} {g : Globals} (h : LayoutAt M g) (hs : M'.size = M.size)
    (hc : ∀ a, card2pileAddr ≤ a → a < arenaAddr → M'.get! a = M.get! a) : LayoutAt M' g where
  size := by rw [hs]; exact h.size
  pos2card p d hp hd := by
    rw [u8_congr (hc _ (by simp [pos2cardAddr, card2pileAddr]; omega)
      (by simp [pos2cardAddr, arenaAddr]; omega))]
    exact h.pos2card p d hp hd
  card2pile c hc' := by
    rw [u8_congr (hc _ (by simp [card2pileAddr]) (by simp [card2pileAddr, arenaAddr]; omega))]
    exact h.card2pile c hc'
  card2depth c hc' := by
    rw [u8_congr (hc _ (by simp [card2depthAddr, card2pileAddr]; omega)
      (by simp [card2depthAddr, arenaAddr]; omega))]
    exact h.card2depth c hc'

theorem PosAt.congr {M M' : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G)
    (hc : ∀ a, P ≤ a → a < P + 36 → M'.get! a = M.get! a) : PosAt M' P G where
  hash := by
    rw [show u32 M' P = u32 M P from readLE_congr fun j hj => hc _ (by omega) (by omega)]
    exact h.hash
  pileDepth i hi := by rw [u8_congr (hc _ (by omega) (by omega))]; exact h.pileDepth i hi
  pileFlute i hi := by rw [u8_congr (hc _ (by omega) (by omega))]; exact h.pileFlute i hi
  aces i hi := by rw [u8_congr (hc _ (by omega) (by omega))]; exact h.aces i hi
  kings i hi := by rw [u8_congr (hc _ (by omega) (by omega))]; exact h.kings i hi
  usedSpace := by rw [u8_congr (hc _ (by omega) (by omega))]; exact h.usedSpace
  freePiles := by rw [u8_congr (hc _ (by omega) (by omega))]; exact h.freePiles
  busyAces := by rw [u8_congr (hc _ (by omega) (by omega))]; exact h.busyAces

/-! ## Reading fields -/

theorem PosAt.get_usedSpace {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) :
    M.get! (P + 32) = G.usedSpace := get!_of_u8 h.usedSpace
theorem PosAt.get_freePiles {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) :
    M.get! (P + 33) = G.freePiles := get!_of_u8 h.freePiles
theorem PosAt.get_busyAces {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) :
    M.get! (P + 34) = G.busyAces := get!_of_u8 h.busyAces
theorem PosAt.get_pileDepth {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 10) : M.get! (P + 4 + i) = G.pileDepth[i] := get!_of_u8 (h.pileDepth i hi)
theorem PosAt.get_pileFlute {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 10) : M.get! (P + 14 + i) = G.pileFlute[i] := get!_of_u8 (h.pileFlute i hi)
theorem PosAt.get_aces {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 4) : M.get! (P + 24 + i) = G.aces[i] := get!_of_u8 (h.aces i hi)
theorem PosAt.get_kings {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 4) : M.get! (P + 28 + i) = G.kings[i] := get!_of_u8 (h.kings i hi)

/-! ## Writing fields -/

theorem PosAt.set_hash {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) (v : UInt32)
    (hsz : P + 36 ≤ M.size) : PosAt (writeLE M P 4 v.toNat) P { G with hash := v } where
  hash := by
    simp only [u32]; rw [readLE_writeLE_four (by omega)]; exact Nat.mod_eq_of_lt v.toNat_lt
  pileDepth j hj := by rw [u8_congr (writeLE_get!_outside (by omega))]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_congr (writeLE_get!_outside (by omega))]; exact h.pileFlute j hj
  aces j hj := by rw [u8_congr (writeLE_get!_outside (by omega))]; exact h.aces j hj
  kings j hj := by rw [u8_congr (writeLE_get!_outside (by omega))]; exact h.kings j hj
  usedSpace := by rw [u8_congr (writeLE_get!_outside (by omega))]; exact h.usedSpace
  freePiles := by rw [u8_congr (writeLE_get!_outside (by omega))]; exact h.freePiles
  busyAces := by rw [u8_congr (writeLE_get!_outside (by omega))]; exact h.busyAces

theorem PosAt.set_pileDepth {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 10) (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 4 + i) v) P { G with pileDepth := G.pileDepth.set i v hi } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by
    by_cases hji : j = i
    · subst hji; rw [u8_set_same (by omega)]; simp
    · rw [u8_set_ne (by omega)]; simp [Ne.symm hji]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_pileFlute {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 10) (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 14 + i) v) P { G with pileFlute := G.pileFlute.set i v hi } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by
    by_cases hji : j = i
    · subst hji; rw [u8_set_same (by omega)]; simp
    · rw [u8_set_ne (by omega)]; simp [Ne.symm hji]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_aces {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 4) (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 24 + i) v) P { G with aces := G.aces.set i v hi } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by
    by_cases hji : j = i
    · subst hji; rw [u8_set_same (by omega)]; simp
    · rw [u8_set_ne (by omega)]; simp [Ne.symm hji]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_kings {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 4) (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 28 + i) v) P { G with kings := G.kings.set i v hi } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by
    by_cases hji : j = i
    · subst hji; rw [u8_set_same (by omega)]; simp
    · rw [u8_set_ne (by omega)]; simp [Ne.symm hji]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_usedSpace {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G)
    (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 32) v) P { G with usedSpace := v } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_same (by omega)]
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_freePiles {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G)
    (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 33) v) P { G with freePiles := v } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_same (by omega)]
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_busyAces {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G)
    (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 34) v) P { G with busyAces := v } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_same (by omega)]

/-! ## Frames

`Outside P M M'`: `M'` differs from `M` at most in the 36 position bytes at `P`. -/

def Outside (P : Nat) (M M' : ByteArray) : Prop :=
  M'.size = M.size ∧ ∀ a, a < P ∨ P + 36 ≤ a → M'.get! a = M.get! a

theorem Outside.refl (P : Nat) (M : ByteArray) : Outside P M M := ⟨rfl, fun _ _ => rfl⟩

theorem Outside.trans {P : Nat} {M M' M'' : ByteArray} (h1 : Outside P M M')
    (h2 : Outside P M' M'') : Outside P M M'' :=
  ⟨h2.1.trans h1.1, fun a ha => (h2.2 a ha).trans (h1.2 a ha)⟩

theorem Outside.set {P : Nat} {M M' : ByteArray} (h : Outside P M M') {a : Nat} (v : UInt8)
    (ha : P ≤ a ∧ a < P + 36) : Outside P M (M'.set! a v) :=
  ⟨by simp [h.1], fun b hb => by
    rw [ByteArray.get!_set!_ne _ _ _ _ (by omega)]; exact h.2 b hb⟩

theorem Outside.write {P : Nat} {M M' : ByteArray} (h : Outside P M M') {a n v : Nat}
    (ha : P ≤ a ∧ a + n ≤ P + 36) : Outside P M (writeLE M' a n v) :=
  ⟨by simp [h.1], fun b hb => by
    rw [writeLE_get!_outside (by omega)]; exact h.2 b hb⟩

/-- Positions live in the arena, above all globals. -/
theorem LayoutAt.outside {M M' : ByteArray} {g : Globals} {P : Nat} (h : LayoutAt M g)
    (hP : arenaAddr ≤ P) (ho : Outside P M M') : LayoutAt M' g :=
  h.congr ho.1 fun a _ ha => ho.2 a (by simp [arenaAddr] at ha hP; omega)

theorem TablesAt.outside {M M' : ByteArray} {P : Nat} (h : TablesAt M)
    (hP : arenaAddr ≤ P) (ho : Outside P M M') : TablesAt M' :=
  h.congr fun a ha => ho.2 a (by simp [arenaAddr, hashmapAddr] at ha hP; omega)

end Seahaven.Webassembly
