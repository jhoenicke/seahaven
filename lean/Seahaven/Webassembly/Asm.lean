import Wasm.Syntax
import Seahaven.Webassembly.AsmAttr

/-!
# A small assembler vocabulary for writing wasm in Lean

Abbreviations for the instructions the hand-written solver uses.  Everything is `i32`.
Loads and stores take the static memory-argument offset, so `lget p; ld8 33` reads the byte
at address `p + 33`.
-/

namespace Seahaven.Webassembly.Asm
open Wasm

/-- `i32.const n`. -/
@[asm] def k (n : Nat) : Instr := .i32_const (UInt32.ofNat n)

@[asm] def lget (i : Nat) : Instr := .local_get i
@[asm] def lset (i : Nat) : Instr := .local_set i
@[asm] def ltee (i : Nat) : Instr := .local_tee i

@[asm] def add  : Instr := .binop .i32 .add
@[asm] def sub  : Instr := .binop .i32 .sub
@[asm] def mul  : Instr := .binop .i32 .mul
@[asm] def divU : Instr := .binop .i32 .div_u
@[asm] def remU : Instr := .binop .i32 .rem_u
@[asm] def and_ : Instr := .binop .i32 .and
@[asm] def or_  : Instr := .binop .i32 .or
@[asm] def xor_ : Instr := .binop .i32 .xor
@[asm] def shl  : Instr := .binop .i32 .shl
@[asm] def shrU : Instr := .binop .i32 .shr_u
@[asm] def ctz  : Instr := .unop .i32 .ctz

@[asm] def eqz : Instr := .eqz .i32
@[asm] def eq  : Instr := .rel .i32 .eq
@[asm] def ne  : Instr := .rel .i32 .ne
@[asm] def ltU : Instr := .rel .i32 .lt_u
@[asm] def gtU : Instr := .rel .i32 .gt_u
@[asm] def leU : Instr := .rel .i32 .le_u
@[asm] def geU : Instr := .rel .i32 .ge_u
@[asm] def gtS : Instr := .rel .i32 .gt_s
@[asm] def leS : Instr := .rel .i32 .le_s

@[asm] def ld8  (off : Nat) : Instr := .load .i32 .w8 false ⟨0, off⟩
@[asm] def ld16 (off : Nat) : Instr := .load .i32 .w16 false ⟨1, off⟩
@[asm] def ld32 (off : Nat) : Instr := .load .i32 .w32 false ⟨2, off⟩
@[asm] def st8  (off : Nat) : Instr := .store .i32 .w8 ⟨0, off⟩
@[asm] def st16 (off : Nat) : Instr := .store .i32 .w16 ⟨1, off⟩
@[asm] def st32 (off : Nat) : Instr := .store .i32 .w32 ⟨2, off⟩

@[asm] def block (b : List Instr) : Instr := .block .empty b
@[asm] def loop (b : List Instr) : Instr := .loop .empty b
@[asm] def ifThen (t : List Instr) : Instr := .if_ .empty t []
@[asm] def ifElse (t e : List Instr) : Instr := .if_ .empty t e
/-- An `if` that leaves one `i32`. -/
@[asm] def ifVal (t e : List Instr) : Instr := .if_ (.val .i32) t e
@[asm] def br (l : Nat) : Instr := .br l
@[asm] def brIf (l : Nat) : Instr := .br_if l
@[asm] def ret : Instr := .return_
@[asm] def call (f : Nat) : Instr := .call f
@[asm] def select : Instr := .select
@[asm] def memCopy : Instr := .memory_copy
@[asm] def memFill : Instr := .memory_fill

/-- `x := (x + 1) & 255`: a `UInt8` increment of a local. -/
@[asm] def inc8 (x : Nat) : List Instr := [lget x, k 1, add, k 255, and_, lset x]
/-- `x := (x - 1) & 255`: a `UInt8` decrement of a local. -/
@[asm] def dec8 (x : Nat) : List Instr := [lget x, k 1, sub, k 255, and_, lset x]

end Seahaven.Webassembly.Asm
