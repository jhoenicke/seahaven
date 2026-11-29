import Seahaven.Wasm.SolverCode8

/-!
# The `moveAces` drain of function 8, restated

`f8drain` is the `while (busyAces) moveAces()` loop of
`SolverConvertFromPilesKings`, with `moveAces`, `SolverRemoveFlute` and a second
copy of `SolverCleanupPile` inlined.  The hash of the position is kept in local 6
for the whole drain (inside the cleanup copy, in local 1) and stored back to the
struct only at the end.  `f8drain_eq` (by `rfl`) cuts it into named pieces:

* `drainIter`: one `moveAces` (the outer loop's body, a do-while on `busyAces`);
* `walkBody`: one step of the foundation walk (the card in local 3);
* `cleanupBlk`: the inlined `removeFlute` + `cleanupPile` tail, a block with result
  the new flute;
* `mergeBlk`/`mergeLoop`: the merge loop, its first iteration peeled;
* `freedBlk`/`freedLoop`: the freed loop;
* `busyIf`, `kingBlk`: the `busyAces` update and the lone-king exit.

Locals: 2 = `F` (frame; struct at `F+12`), 4 = `F+16` (pileDepth), 13 = `F+36`
(aces), 15 = `F+40` (kings), 24 = `F+26` (pileFlute), 6 = hash, 16 = forcedKings
accumulator, 17 = this `moveAces`' forcedKings, 21 = suit, 22 = `&aces[suit]`,
8 = card, 5 = found.
-/

namespace Wasm.SolverCode8

open Wasm

def mergeLoop : List Instr :=
  [ .local_get 1, .local_get 20, .binop .i32 .sub, .local_set 1, .local_get 25, .local_get 3,
    .i32_const 1, .binop .i32 .sub, .local_tee 3, .binop .i32 .add, .i32_const 2,
    .binop .i32 .sub, .load .i32 .w8 false ⟨0, 0⟩, .local_tee 12, .local_get 9, .i32_const 1,
    .binop .i32 .add, .rel .i32 .ne,
    .if_ .empty [ .local_get 3, .local_set 10, .local_get 7, .local_set 5, .br 2] [],
    .local_get 12, .local_set 9, .local_get 7, .i32_const 1, .binop .i32 .add, .local_tee 7,
    .local_get 5, .rel .i32 .ne, .br_if 0]

/-- After the first merge succeeded: assume the whole pile merges (depth 1, hash
`h - d·ph`), then check. -/
def mergeRest : List Instr :=
  [ .i32_const 2, .local_get 3, .local_get 3, .i32_const 2, .rel .i32 .ge_u, .select,
    .i32_const 1, .binop .i32 .sub, .local_set 10, .local_get 6, .local_get 20, .i32_const 2,
    .local_get 3, .local_get 3, .i32_const 2, .rel .i32 .le_u, .select, .local_tee 5,
    .binop .i32 .mul, .binop .i32 .sub, .local_set 6, .local_get 7, .i32_const 255,
    .binop .i32 .and, .i32_const 3, .rel .i32 .lt_u,
    .if_ .empty [ .local_get 6, .local_set 1, .br 1] [],
    .i32_const 2, .local_set 7, .loop .empty mergeLoop, .local_get 6, .local_set 1]

def mergeBlk : List Instr :=
  [ .local_get 3, .i32_const 1, .rel .i32 .eq,
    .if_ .empty [ .i32_const 1, .local_set 5, .local_get 11, .local_set 9, .br 1] [],
    .i32_const 1, .local_set 5, .local_get 9, .i32_const 2, .binop .i32 .sub,
    .load .i32 .w8 false ⟨0, 0⟩, .local_tee 9, .local_get 11, .i32_const 1, .binop .i32 .add,
    .rel .i32 .ne,
    .if_ .empty [ .local_get 3, .local_set 10, .local_get 11, .local_set 9, .br 1] []] ++
  mergeRest

def freedLoop : List Instr :=
  [ .local_get 2, .local_get 7, .i32_const 1, .binop .i32 .sub, .local_tee 7,
    .store .i32 .w8 ⟨0, 44⟩, .local_get 5, .i32_const 1, .binop .i32 .add, .local_set 5,
    .local_get 3, .i32_const 1, .binop .i32 .sub, .local_tee 3, .local_get 11,
    .load .i32 .w8 false ⟨0, 0⟩, .local_tee 6, .rel .i32 .le_u, .br_if 1, .local_get 3,
    .load .i32 .w8 false ⟨0, 2098688⟩, .local_get 4, .local_get 3,
    .load .i32 .w8 false ⟨0, 2098624⟩, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
    .rel .i32 .ge_u, .br_if 0]

def freedBlk : List Instr :=
  [ .local_get 11, .i32_const 1, .binop .i32 .sub, .local_tee 3, .local_get 13, .local_get 14,
    .binop .i32 .add, .local_tee 11, .load .i32 .w8 false ⟨0, 0⟩, .local_tee 6, .rel .i32 .le_s,
    .br_if 0, .local_get 3, .load .i32 .w8 false ⟨0, 2098688⟩, .local_get 4, .local_get 3,
    .load .i32 .w8 false ⟨0, 2098624⟩, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
    .rel .i32 .lt_u, .br_if 0, .local_get 2, .load .i32 .w8 false ⟨0, 44⟩, .local_set 7,
    .loop .empty freedLoop]

def busyIf : List Instr :=
  [ .local_get 3, .local_get 6, .rel .i32 .eq,
    .if_ .empty [ .local_get 2, .local_get 2, .load .i32 .w8 false ⟨0, 46⟩, .i32_const 1,
      .local_get 14, .binop .i32 .shl, .binop .i32 .or, .store .i32 .w8 ⟨0, 46⟩] []]

def kingBlk : List Instr :=
  [ .local_get 10, .i32_const 1, .rel .i32 .ne, .br_if 0, .i32_const 1, .local_set 10,
    .local_get 9, .i32_const 15, .binop .i32 .and, .i32_const 13, .rel .i32 .ne, .br_if 0,
    .local_get 2, .local_get 2, .load .i32 .w8 false ⟨0, 45⟩, .i32_const 1, .binop .i32 .add,
    .store .i32 .w8 ⟨0, 45⟩, .local_get 2, .local_get 2, .load .i32 .w8 false ⟨0, 44⟩,
    .local_get 5, .binop .i32 .add, .store .i32 .w8 ⟨0, 44⟩, .local_get 14, .local_get 15,
    .binop .i32 .add, .local_tee 9, .local_get 9, .load .i32 .w8 false ⟨0, 0⟩, .local_get 5,
    .binop .i32 .sub, .store .i32 .w8 ⟨0, 0⟩, .local_get 1, .local_get 20, .binop .i32 .sub,
    .local_set 6, .local_get 14, .i32_const 1, .binop .i32 .shl,
    .load .i32 .w16 false ⟨1, 1336⟩, .local_get 17, .binop .i32 .and, .local_set 17,
    .i32_const 0, .local_set 10, .i32_const 1, .br 1]

/-- The empty-pile exit of the cleanup. -/
def emptyIf : List Instr :=
  [ .local_get 7, .i32_const 255, .binop .i32 .and, .local_tee 3, .eqz .i32,
    .if_ .empty [ .local_get 2, .local_get 2, .load .i32 .w8 false ⟨0, 45⟩, .i32_const 1,
      .binop .i32 .add, .store .i32 .w8 ⟨0, 45⟩, .i32_const 0, .local_set 10, .local_get 1,
      .local_set 6, .i32_const 1, .br 1] []]

def mergeSetup : List Instr :=
  [ .local_get 18, .i32_const 5, .binop .i32 .mul, .i32_const 2098752, .binop .i32 .add,
    .local_tee 25, .local_get 3, .binop .i32 .add, .local_tee 9, .i32_const 1,
    .binop .i32 .sub, .load .i32 .w8 false ⟨0, 0⟩, .local_tee 11, .i32_const 4,
    .binop .i32 .shr_u, .local_set 14, .i32_const 1, .local_set 10]

/-- The nonempty-pile cleanup, after `mergeSetup`. -/
def cleanupTail : List Instr :=
  [.block .empty mergeBlk, .block .empty freedBlk] ++ busyIf ++ [.block .empty kingBlk] ++
    [.local_get 1, .local_set 6, .local_get 5]

def cleanupBlk : List Instr := emptyIf ++ mergeSetup ++ cleanupTail

/-- The card is on top of its pile: put it on the foundation, `removeFlute`. -/
def onTopStores : List Instr :=
  [ .local_get 22, .local_get 8, .store .i32 .w8 ⟨0, 0⟩, .local_get 19, .local_get 19,
    .load .i32 .w8 false ⟨0, 0⟩, .i32_const 1, .binop .i32 .sub, .local_tee 7,
    .store .i32 .w8 ⟨0, 0⟩, .local_get 6, .local_get 18, .i32_const 2, .binop .i32 .shl,
    .load .i32 .w32 false ⟨2, 1296⟩, .local_tee 20, .binop .i32 .sub, .local_set 1]

def onTopPost : List Instr :=
  [ .local_set 3, .local_get 19, .local_get 10, .store .i32 .w8 ⟨0, 0⟩, .local_get 18,
    .local_get 24, .binop .i32 .add, .local_get 3, .store .i32 .w8 ⟨0, 0⟩, .i32_const 0]

def buriedIf : List Instr :=
  [ .local_get 9, .local_get 3, .i32_const 1, .binop .i32 .add, .rel .i32 .ne,
    .if_ .empty [ .local_get 1, .local_set 8, .br 2] []]

def notFree : List Instr := buriedIf ++ onTopStores ++ [.block (.val .i32) cleanupBlk] ++ onTopPost

def cardHead : List Instr :=
  [ .local_get 3, .local_tee 8, .load .i32 .w8 false ⟨0, 2098688⟩, .local_tee 3, .local_get 4,
    .local_get 8, .load .i32 .w8 false ⟨0, 2098624⟩, .local_tee 18, .binop .i32 .add,
    .local_tee 19, .load .i32 .w8 false ⟨0, 0⟩, .local_tee 9, .rel .i32 .ge_u]

def walkTail : List Instr :=
  [ .local_set 5, .local_get 8, .local_tee 1, .i32_const 1, .binop .i32 .add, .local_tee 3,
    .i32_const 14, .binop .i32 .and, .i32_const 14, .rel .i32 .ne, .br_if 1]

def walkBody : List Instr :=
  cardHead ++ [.if_ (.val .i32) [.local_get 5, .i32_const 1, .binop .i32 .add] notFree] ++ walkTail

def walkPre : List Instr :=
  [ .local_get 13, .local_get 3, .unop .i32 .ctz, .local_tee 21, .binop .i32 .add,
    .local_tee 22, .load .i32 .w8 false ⟨0, 0⟩, .local_tee 1, .i32_const 1, .binop .i32 .add,
    .local_tee 3, .i32_const 14, .binop .i32 .and, .i32_const 14, .rel .i32 .eq,
    .if_ .empty [ .local_get 1, .local_set 8, .br 1] []]

def walkBlk : List Instr :=
  walkPre ++ [.loop .empty [.block .empty walkBody]] ++
    [.local_get 16, .local_get 17, .binop .i32 .and, .local_set 16]

def drainPost : List Instr :=
  [ .local_get 2, .local_get 2, .load .i32 .w8 false ⟨0, 44⟩, .local_get 5, .binop .i32 .sub,
    .store .i32 .w8 ⟨0, 44⟩, .local_get 22, .local_get 8, .store .i32 .w8 ⟨0, 0⟩, .local_get 8,
    .i32_const 15, .binop .i32 .and, .i32_const 13, .rel .i32 .eq,
    .if_ .empty [ .local_get 15, .local_get 21, .binop .i32 .add, .local_get 8,
      .store .i32 .w8 ⟨0, 0⟩] [],
    .local_get 2, .local_get 2, .load .i32 .w8 false ⟨0, 46⟩, .i32_const 4294967295,
    .local_get 21, .binop .i32 .shl, .binop .i32 .add, .local_tee 3, .store .i32 .w8 ⟨0, 46⟩,
    .local_get 3, .i32_const 255, .binop .i32 .and, .br_if 0]

def drainIter : List Instr :=
  [.i32_const 65535, .local_set 17, .i32_const 0, .local_set 5, .block .empty walkBlk] ++ drainPost

set_option maxRecDepth 100000 in
theorem f8drain_eq : f8drain =
    [.local_get 2, .i32_const 26, .binop .i32 .add, .local_set 24, .loop .empty drainIter,
     .local_get 2, .local_get 6, .store .i32 .w32 ⟨2, 12⟩] := rfl

end Wasm.SolverCode8
