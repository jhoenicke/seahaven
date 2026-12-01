import Wasm.Syntax

/-!
# A small assembler vocabulary for writing wasm in Lean

Abbreviations for the instructions the hand-written solver uses.  Everything is `i32`.
Loads and stores take the static memory-argument offset, so `lget p; ld8 33` reads the byte
at address `p + 33`.
-/

namespace Seahaven.Webassembly.Asm
open Wasm

/-- `i32.const`, from an integer (negative values wrap). -/
def k (n : Int) : Instr := .i32_const (UInt32.ofNat (n % 2^32).toNat)

def lget (i : Nat) : Instr := .local_get i
def lset (i : Nat) : Instr := .local_set i
def ltee (i : Nat) : Instr := .local_tee i

def add  : Instr := .binop .i32 .add
def sub  : Instr := .binop .i32 .sub
def mul  : Instr := .binop .i32 .mul
def divU : Instr := .binop .i32 .div_u
def remU : Instr := .binop .i32 .rem_u
def and_ : Instr := .binop .i32 .and
def or_  : Instr := .binop .i32 .or
def xor_ : Instr := .binop .i32 .xor
def shl  : Instr := .binop .i32 .shl
def shrU : Instr := .binop .i32 .shr_u
def ctz  : Instr := .unop .i32 .ctz

def eqz : Instr := .eqz .i32
def eq  : Instr := .rel .i32 .eq
def ne  : Instr := .rel .i32 .ne
def ltU : Instr := .rel .i32 .lt_u
def gtU : Instr := .rel .i32 .gt_u
def leU : Instr := .rel .i32 .le_u
def geU : Instr := .rel .i32 .ge_u
def gtS : Instr := .rel .i32 .gt_s
def leS : Instr := .rel .i32 .le_s

def ld8  (off : Nat) : Instr := .load .i32 .w8 false ⟨0, off⟩
def ld16 (off : Nat) : Instr := .load .i32 .w16 false ⟨1, off⟩
def ld32 (off : Nat) : Instr := .load .i32 .w32 false ⟨2, off⟩
def st8  (off : Nat) : Instr := .store .i32 .w8 ⟨0, off⟩
def st16 (off : Nat) : Instr := .store .i32 .w16 ⟨1, off⟩
def st32 (off : Nat) : Instr := .store .i32 .w32 ⟨2, off⟩

def block (b : List Instr) : Instr := .block .empty b
def loop (b : List Instr) : Instr := .loop .empty b
def ifThen (t : List Instr) : Instr := .if_ .empty t []
def ifElse (t e : List Instr) : Instr := .if_ .empty t e
/-- An `if` that leaves one `i32`. -/
def ifVal (t e : List Instr) : Instr := .if_ (.val .i32) t e
def br (l : Nat) : Instr := .br l
def brIf (l : Nat) : Instr := .br_if l
def ret : Instr := .return_
def call (f : Nat) : Instr := .call f
def select : Instr := .select
def memCopy : Instr := .memory_copy
def memFill : Instr := .memory_fill

/-- `x := (x + 1) & 255`: a `UInt8` increment of a local. -/
def inc8 (x : Nat) : List Instr := [lget x, k 1, add, k 255, and_, lset x]
/-- `x := (x - 1) & 255`: a `UInt8` decrement of a local. -/
def dec8 (x : Nat) : List Instr := [lget x, k 1, sub, k 255, and_, lset x]

end Seahaven.Webassembly.Asm
