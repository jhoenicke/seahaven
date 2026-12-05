/-!
# WebAssembly abstract syntax (integer subset)

The abstract syntax of the WebAssembly 2.0 core language, restricted to what
the solver binary needs: integer types, structured control flow, direct calls,
one linear memory with the bulk `memory.copy`/`memory.fill` instructions, and
mutable globals.  Floating point, tables, indirect calls, references and SIMD
are left out; the decoder rejects a binary that uses them.

Instructions are nested (`block`/`loop`/`if` carry their bodies), as in the
abstract syntax of the specification, so no `end`/`else` markers remain.
-/

namespace Wasm

inductive ValType where
  | i32 | i64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The type annotation of a structured instruction. -/
inductive BlockType where
  | empty
  | val (t : ValType)
  | idx (typeIdx : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

structure MemArg where
  align  : Nat
  offset : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

inductive IUnOp where
  | clz | ctz | popcnt
  deriving Repr, BEq, DecidableEq

inductive IBinOp where
  | add | sub | mul | div_s | div_u | rem_s | rem_u
  | and | or | xor | shl | shr_s | shr_u | rotl | rotr
  deriving Repr, BEq, DecidableEq

inductive IRelOp where
  | eq | ne | lt_s | lt_u | gt_s | gt_u | le_s | le_u | ge_s | ge_u
  deriving Repr, BEq, DecidableEq

/-- Access width of a load or store in bytes, and sign extension for loads. -/
inductive Width where
  | w8 | w16 | w32 | w64
  deriving Repr, BEq, DecidableEq

def Width.bytes : Width → Nat
  | .w8 => 1 | .w16 => 2 | .w32 => 4 | .w64 => 8

inductive Instr where
  -- control
  | unreachable
  | nop
  | block (bt : BlockType) (body : List Instr)
  | loop (bt : BlockType) (body : List Instr)
  | if_ (bt : BlockType) (thn els : List Instr)
  | br (l : Nat)
  | br_if (l : Nat)
  | br_table (ls : List Nat) (default : Nat)
  | return_
  | call (f : Nat)
  -- parametric
  | drop
  | select
  -- variables
  | local_get (i : Nat)
  | local_set (i : Nat)
  | local_tee (i : Nat)
  | global_get (i : Nat)
  | global_set (i : Nat)
  -- memory: `load t w signed` loads `w` bytes into a value of type `t`
  | load (t : ValType) (w : Width) (signed : Bool) (m : MemArg)
  | store (t : ValType) (w : Width) (m : MemArg)
  | memory_size
  | memory_grow
  | memory_copy
  | memory_fill
  -- numeric
  | i32_const (v : UInt32)
  | i64_const (v : UInt64)
  | eqz (t : ValType)
  | rel (t : ValType) (op : IRelOp)
  | unop (t : ValType) (op : IUnOp)
  | binop (t : ValType) (op : IBinOp)
  | i32_wrap_i64
  | i64_extend_i32 (signed : Bool)
  /-- `iN.extendM_s`: sign-extend the low `w` bytes in place. -/
  | extend_s (t : ValType) (w : Width)
  deriving Repr, BEq, Inhabited

structure FuncType where
  params  : List ValType
  results : List ValType
  deriving Repr, BEq, Inhabited

structure Import where
  module  : String
  name    : String
  typeIdx : Nat     -- only function imports are supported
  deriving Repr, BEq

structure Func where
  typeIdx : Nat
  locals  : List ValType
  body    : List Instr
  deriving Repr, BEq, Inhabited

structure Limits where
  min : Nat
  max : Option Nat
  deriving Repr, BEq

/-- A global with a constant initializer. -/
structure Global where
  type    : ValType
  mutable : Bool
  init    : Instr      -- `i32_const` or `i64_const`
  deriving Repr, BEq

inductive ExportDesc where
  | func (i : Nat) | table (i : Nat) | mem (i : Nat) | global (i : Nat)
  deriving Repr, BEq

structure Export where
  name : String
  desc : ExportDesc
  deriving Repr, BEq

/-- An active data segment for memory 0 with a constant `i32` offset. -/
structure Data where
  offset : Nat
  bytes  : List UInt8
  deriving Repr, BEq

structure Module where
  types   : List FuncType
  imports : List Import
  funcs   : List Func
  mems    : List Limits
  globals : List Global
  exports : List Export
  datas   : List Data
  deriving Repr, BEq

/-- Function index space: imports first, then the module's own functions. -/
def Module.funcType? (m : Module) (f : Nat) : Option FuncType :=
  let ti := if h : f < m.imports.length then some m.imports[f].typeIdx
            else (m.funcs[f - m.imports.length]?).map (·.typeIdx)
  ti.bind (m.types[·]?)

end Wasm
