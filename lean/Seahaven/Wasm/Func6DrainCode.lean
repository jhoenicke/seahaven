import Wasm.Syntax
import Seahaven.Wasm.Func6PileCode

/-!
# Func 6: the `busyAces` drain, cut like func 8's

`pDrainBody` is `if (busyAces) { hash → local 7; do moveAces while (busyAces); store hash }`,
the same compiled code as func 8's `f8drain` (`DrainCode.lean`) up to the locals the compiler
chose and the struct base: func 6's child struct is at `F` (local 2), so its offsets are
func 8's minus 12.  The pieces carry func 8's names with a `6` suffix; `pDrainBody_eq` checks
the cut by `rfl`.

Locals: 2 = `F`, 7 = hash, 17 = `F+4` (pileDepth), 29 = `F+24` (aces), 28 = `F+28` (kings),
21 = forcedKings accumulator, 22 = this `moveAces`' forcedKings, 30 = suit, 31 = `&aces[suit]`,
3 = card, 6 = found, 1 = busy.
-/

namespace Wasm.Func6DrainCode

open Wasm

def dHead6 : List Instr := [
    .local_get 2,
    .load .i32 .w32 false ⟨2, 0⟩,
    .local_set 7]

def dTail6 : List Instr := [
    .local_get 2,
    .local_get 7,
    .store .i32 .w32 ⟨2, 0⟩]

def drainPre6 : List Instr := [
    .i32_const 65535,
    .local_set 22,
    .i32_const 0,
    .local_set 6]

def drainPost6 : List Instr := [
    .local_get 2,
    .local_get 2,
    .load .i32 .w8 false ⟨0, 32⟩,
    .local_get 6,
    .binop .i32 .sub,
    .store .i32 .w8 ⟨0, 32⟩,
    .local_get 31,
    .local_get 3,
    .store .i32 .w8 ⟨0, 0⟩,
    .local_get 3,
    .i32_const 15,
    .binop .i32 .and,
    .i32_const 13,
    .rel .i32 .eq,
    .if_ .empty [
      .local_get 28,
      .local_get 30,
      .binop .i32 .add,
      .local_get 3,
      .store .i32 .w8 ⟨0, 0⟩] [],
    .local_get 2,
    .local_get 2,
    .load .i32 .w8 false ⟨0, 34⟩,
    .i32_const 4294967295,
    .local_get 30,
    .binop .i32 .shl,
    .binop .i32 .add,
    .local_tee 1,
    .store .i32 .w8 ⟨0, 34⟩,
    .local_get 1,
    .i32_const 255,
    .binop .i32 .and,
    .br_if 0]

def walkPre6 : List Instr := [
    .local_get 29,
    .local_get 1,
    .unop .i32 .ctz,
    .local_tee 30,
    .binop .i32 .add,
    .local_tee 31,
    .load .i32 .w8 false ⟨0, 0⟩,
    .local_tee 4,
    .i32_const 1,
    .binop .i32 .add,
    .local_tee 1,
    .i32_const 14,
    .binop .i32 .and,
    .i32_const 14,
    .rel .i32 .eq,
    .if_ .empty [
      .local_get 4,
      .local_set 3,
      .br 1] []]

def walkEnd6 : List Instr := [
    .local_get 21,
    .local_get 22,
    .binop .i32 .and,
    .local_set 21]

def cardHead6 : List Instr := [
    .local_get 1,
    .local_tee 3,
    .load .i32 .w8 false ⟨0, 2098688⟩,
    .local_tee 5,
    .local_get 17,
    .local_get 1,
    .load .i32 .w8 false ⟨0, 2098624⟩,
    .local_tee 23,
    .binop .i32 .add,
    .local_tee 24,
    .load .i32 .w8 false ⟨0, 0⟩,
    .local_tee 1,
    .rel .i32 .ge_u]

def freeArm6 : List Instr := [
    .local_get 6,
    .i32_const 1,
    .binop .i32 .add]

def walkTail6 : List Instr := [
    .local_set 6,
    .local_get 3,
    .local_set 4,
    .local_get 3,
    .i32_const 1,
    .binop .i32 .add,
    .local_tee 1,
    .i32_const 14,
    .binop .i32 .and,
    .i32_const 14,
    .rel .i32 .ne,
    .br_if 1]

def buriedIf6 : List Instr := [
    .local_get 1,
    .local_get 5,
    .i32_const 1,
    .binop .i32 .add,
    .rel .i32 .ne,
    .if_ .empty [
      .local_get 4,
      .local_set 3,
      .br 2] []]

def onTopStores6 : List Instr := [
    .local_get 31,
    .local_get 3,
    .store .i32 .w8 ⟨0, 0⟩,
    .local_get 24,
    .local_get 24,
    .load .i32 .w8 false ⟨0, 0⟩,
    .i32_const 1,
    .binop .i32 .sub,
    .local_tee 13,
    .store .i32 .w8 ⟨0, 0⟩,
    .local_get 7,
    .local_get 23,
    .i32_const 2,
    .binop .i32 .shl,
    .load .i32 .w32 false ⟨2, 1296⟩,
    .local_tee 25,
    .binop .i32 .sub,
    .local_set 4]

def onTopPost6 : List Instr := [
    .local_set 1,
    .local_get 24,
    .local_get 11,
    .store .i32 .w8 ⟨0, 0⟩,
    .local_get 20,
    .local_get 23,
    .binop .i32 .add,
    .local_get 1,
    .store .i32 .w8 ⟨0, 0⟩,
    .i32_const 0]

def emptyIf6 : List Instr := [
    .local_get 13,
    .i32_const 255,
    .binop .i32 .and,
    .local_tee 1,
    .eqz .i32,
    .if_ .empty [
      .local_get 2,
      .local_get 2,
      .load .i32 .w8 false ⟨0, 33⟩,
      .i32_const 1,
      .binop .i32 .add,
      .store .i32 .w8 ⟨0, 33⟩,
      .i32_const 0,
      .local_set 11,
      .local_get 4,
      .local_set 7,
      .i32_const 1,
      .br 1] []]

def mergeSetup6 : List Instr := [
    .local_get 23,
    .i32_const 5,
    .binop .i32 .mul,
    .i32_const 2098752,
    .binop .i32 .add,
    .local_tee 14,
    .local_get 1,
    .binop .i32 .add,
    .local_tee 5,
    .i32_const 1,
    .binop .i32 .sub,
    .load .i32 .w8 false ⟨0, 0⟩,
    .local_tee 10,
    .i32_const 4,
    .binop .i32 .shr_u,
    .local_set 18,
    .i32_const 1,
    .local_set 11]

def busyIf6 : List Instr := [
    .local_get 1,
    .local_get 7,
    .rel .i32 .eq,
    .if_ .empty [
      .local_get 2,
      .local_get 2,
      .load .i32 .w8 false ⟨0, 34⟩,
      .i32_const 1,
      .local_get 18,
      .binop .i32 .shl,
      .binop .i32 .or,
      .store .i32 .w8 ⟨0, 34⟩] []]

def cleanupEnd6 : List Instr := [
    .local_get 4,
    .local_set 7,
    .local_get 6]

def mergeHead6 : List Instr := [
    .local_get 1,
    .i32_const 1,
    .rel .i32 .eq,
    .if_ .empty [
      .i32_const 1,
      .local_set 6,
      .local_get 10,
      .local_set 5,
      .br 1] [],
    .i32_const 1,
    .local_set 6,
    .local_get 5,
    .i32_const 2,
    .binop .i32 .sub,
    .load .i32 .w8 false ⟨0, 0⟩,
    .local_tee 5,
    .local_get 10,
    .i32_const 1,
    .binop .i32 .add,
    .rel .i32 .ne,
    .if_ .empty [
      .local_get 1,
      .local_set 11,
      .local_get 10,
      .local_set 5,
      .br 1] []]

def mergeRestPre6 : List Instr := [
    .i32_const 2,
    .local_get 1,
    .local_get 1,
    .i32_const 2,
    .rel .i32 .ge_u,
    .select,
    .i32_const 1,
    .binop .i32 .sub,
    .local_set 11,
    .local_get 7,
    .local_get 25,
    .i32_const 2,
    .local_get 1,
    .local_get 1,
    .i32_const 2,
    .rel .i32 .le_u,
    .select,
    .local_tee 6,
    .binop .i32 .mul,
    .binop .i32 .sub,
    .local_set 7,
    .local_get 13,
    .i32_const 255,
    .binop .i32 .and,
    .i32_const 3,
    .rel .i32 .lt_u,
    .if_ .empty [
      .local_get 7,
      .local_set 4,
      .br 1] [],
    .i32_const 2,
    .local_set 8]

def mergeRestPost6 : List Instr := [
    .local_get 7,
    .local_set 4]

def mergeLoop6 : List Instr := [
    .local_get 4,
    .local_get 25,
    .binop .i32 .sub,
    .local_set 4,
    .local_get 14,
    .local_get 1,
    .i32_const 1,
    .binop .i32 .sub,
    .local_tee 1,
    .binop .i32 .add,
    .i32_const 2,
    .binop .i32 .sub,
    .load .i32 .w8 false ⟨0, 0⟩,
    .local_tee 13,
    .local_get 5,
    .i32_const 1,
    .binop .i32 .add,
    .rel .i32 .ne,
    .if_ .empty [
      .local_get 1,
      .local_set 11,
      .local_get 8,
      .local_set 6,
      .br 2] [],
    .local_get 13,
    .local_set 5,
    .local_get 8,
    .i32_const 1,
    .binop .i32 .add,
    .local_tee 8,
    .local_get 6,
    .rel .i32 .ne,
    .br_if 0]

def freedPre6 : List Instr := [
    .local_get 10,
    .i32_const 1,
    .binop .i32 .sub,
    .local_tee 1,
    .local_get 18,
    .local_get 29,
    .binop .i32 .add,
    .local_tee 10,
    .load .i32 .w8 false ⟨0, 0⟩,
    .local_tee 7,
    .rel .i32 .le_s,
    .br_if 0,
    .local_get 1,
    .load .i32 .w8 false ⟨0, 2098688⟩,
    .local_get 17,
    .local_get 1,
    .load .i32 .w8 false ⟨0, 2098624⟩,
    .binop .i32 .add,
    .load .i32 .w8 false ⟨0, 0⟩,
    .rel .i32 .lt_u,
    .br_if 0,
    .local_get 2,
    .load .i32 .w8 false ⟨0, 32⟩,
    .local_set 8]

def freedLoop6 : List Instr := [
    .local_get 2,
    .local_get 8,
    .i32_const 1,
    .binop .i32 .sub,
    .local_tee 8,
    .store .i32 .w8 ⟨0, 32⟩,
    .local_get 6,
    .i32_const 1,
    .binop .i32 .add,
    .local_set 6,
    .local_get 1,
    .i32_const 1,
    .binop .i32 .sub,
    .local_tee 1,
    .local_get 10,
    .load .i32 .w8 false ⟨0, 0⟩,
    .local_tee 7,
    .rel .i32 .le_u,
    .br_if 1,
    .local_get 1,
    .load .i32 .w8 false ⟨0, 2098688⟩,
    .local_get 17,
    .local_get 1,
    .load .i32 .w8 false ⟨0, 2098624⟩,
    .binop .i32 .add,
    .load .i32 .w8 false ⟨0, 0⟩,
    .rel .i32 .ge_u,
    .br_if 0]

def kingBlk6 : List Instr := [
    .local_get 11,
    .i32_const 1,
    .rel .i32 .ne,
    .br_if 0,
    .i32_const 1,
    .local_set 11,
    .local_get 5,
    .i32_const 15,
    .binop .i32 .and,
    .i32_const 13,
    .rel .i32 .ne,
    .br_if 0,
    .local_get 2,
    .local_get 2,
    .load .i32 .w8 false ⟨0, 33⟩,
    .i32_const 1,
    .binop .i32 .add,
    .store .i32 .w8 ⟨0, 33⟩,
    .local_get 2,
    .local_get 2,
    .load .i32 .w8 false ⟨0, 32⟩,
    .local_get 6,
    .binop .i32 .add,
    .store .i32 .w8 ⟨0, 32⟩,
    .local_get 18,
    .local_get 28,
    .binop .i32 .add,
    .local_tee 5,
    .local_get 5,
    .load .i32 .w8 false ⟨0, 0⟩,
    .local_get 6,
    .binop .i32 .sub,
    .store .i32 .w8 ⟨0, 0⟩,
    .local_get 4,
    .local_get 25,
    .binop .i32 .sub,
    .local_set 7,
    .local_get 18,
    .i32_const 1,
    .binop .i32 .shl,
    .load .i32 .w16 false ⟨1, 1336⟩,
    .local_get 22,
    .binop .i32 .and,
    .local_set 22,
    .i32_const 0,
    .local_set 11,
    .i32_const 1,
    .br 1]


def mergeBlk6 : List Instr := mergeHead6 ++ mergeRestPre6 ++ [.loop .empty mergeLoop6] ++ mergeRestPost6

def freedBlk6 : List Instr := freedPre6 ++ [.loop .empty freedLoop6]

def cleanupBlk6 : List Instr :=
  emptyIf6 ++ mergeSetup6 ++ [.block .empty mergeBlk6, .block .empty freedBlk6] ++ busyIf6 ++
    [.block .empty kingBlk6] ++ cleanupEnd6

def notFree6 : List Instr := buriedIf6 ++ onTopStores6 ++ [.block (.val .i32) cleanupBlk6] ++ onTopPost6

def walkBody6 : List Instr := cardHead6 ++ [.if_ (.val .i32) freeArm6 notFree6] ++ walkTail6

def walkBlk6 : List Instr := walkPre6 ++ [.loop .empty [.block .empty walkBody6]] ++ walkEnd6

def drainIter6 : List Instr := drainPre6 ++ [.block .empty walkBlk6] ++ drainPost6

set_option maxRecDepth 100000 in
theorem pDrainBody_eq : Func6PileCode.pDrainBody = dHead6 ++ [.loop .empty drainIter6] ++ dTail6 := rfl

end Wasm.Func6DrainCode
