import Wasm.Syntax

/-!
# WebAssembly binary decoder

Decodes the binary format (spec chapter 5) into `Wasm.Module`, for the subset
in `Syntax.lean`.  Anything outside the subset is an error, so a successful
decode means every byte of the code was understood.

The input is consumed as a list of bytes from the front, so that each byte is read
in constant time also when the kernel evaluates the decoder.  The decoder is total: nested instruction sequences are parsed with a fuel
argument that is the number of input bytes, since every instruction consumes
at least one byte.  Loops run over `List.replicate n ()` rather than `[0 : n]`:
`Std.Range`'s loop is well-founded recursion, which the kernel cannot evaluate
efficiently, and the decoder is evaluated by the kernel on the deployed binary.
-/

namespace Wasm.Decode

/-- The parser monad.  The reader is the size of the whole input; the state is the
input not yet consumed together with the current position (the number of bytes
consumed). -/
abbrev P := ReaderT Nat (StateT (List UInt8 × Nat) (Except String))

/-- The current position. -/
def pos : P Nat := return (← get).2

def fail {α} (msg : String) : P α := do
  throw s!"at byte {← pos}: {msg}"

def byte : P UInt8 := do
  match ← get with
  | (b :: rest, p) =>
    set (rest, p + 1)
    return b
  | ([], _) => fail "unexpected end of input"

/-- Skips forward to position `target` (at or after the current position). -/
def skipTo (target : Nat) : P Unit :=
  modify fun (rest, p) => (rest.drop (target - p), target)

def expectByte (b : UInt8) (what : String) : P Unit := do
  let x ← byte
  unless x == b do fail s!"expected {what} ({b}), got {x}"

/-- Unsigned LEB128 with at most `bits` bits. -/
def uleb (bits : Nat) : P Nat := do
  let mut result := 0
  let mut shift := 0
  for _ in List.replicate ((bits + 6) / 7) () do
    let b ← byte
    result := result ||| ((b.toNat &&& 0x7f) <<< shift)
    shift := shift + 7
    if b &&& 0x80 == 0 then
      if result ≥ 2 ^ bits then fail "LEB128 value out of range"
      return result
  fail "LEB128 too long"

/-- Signed LEB128 with at most `bits` bits, returned as an `Int`. -/
def sleb (bits : Nat) : P Int := do
  let mut result : Nat := 0
  let mut shift := 0
  for _ in List.replicate ((bits + 6) / 7) () do
    let b ← byte
    result := result ||| ((b.toNat &&& 0x7f) <<< shift)
    shift := shift + 7
    if b &&& 0x80 == 0 then
      let v : Int := if b &&& 0x40 != 0 then (result : Int) - 2 ^ shift else result
      if v < -(2 ^ (bits - 1)) || v ≥ 2 ^ (bits - 1) then fail "signed LEB128 out of range"
      return v
  fail "signed LEB128 too long"

def u32 : P Nat := uleb 32

def vec {α} (p : P α) : P (List α) := do
  let n ← u32
  let mut acc := #[]
  for _ in List.replicate n () do
    acc := acc.push (← p)
  return acc.toList

def bytesN (n : Nat) : P (List UInt8) := do
  let mut acc := #[]
  for _ in List.replicate n () do
    acc := acc.push (← byte)
  return acc.toList

def name : P String := do
  let n ← u32
  let bs ← bytesN n
  match String.fromUTF8? (ByteArray.mk bs.toArray) with
  | some s => return s
  | none => fail "invalid UTF-8 in name"

def valType : P ValType := do
  match ← byte with
  | 0x7f => pure (.i32)
  | 0x7e => pure (.i64)
  | b => fail s!"unsupported value type {b}"

def blockType : P BlockType := do
  match ← get with
  | (0x40 :: rest, p) => set (rest, p + 1); return .empty
  | (0x7f :: rest, p) => set (rest, p + 1); return .val .i32
  | (0x7e :: rest, p) => set (rest, p + 1); return .val .i64
  | _ =>
    let i ← sleb 33
    if i < 0 then fail "unsupported block type"
    return .idx i.toNat

def memArg : P MemArg := do
  let a ← u32
  let o ← u32
  return { align := a, offset := o }

def toU32 (i : Int) : UInt32 := UInt32.ofNat (i % 2 ^ 32).toNat
def toU64 (i : Int) : UInt64 := UInt64.ofNat (i % 2 ^ 64).toNat

/-- How an instruction sequence ended. -/
inductive Term where
  | end_ | else_

def relOps : List IRelOp := [.eq, .ne, .lt_s, .lt_u, .gt_s, .gt_u, .le_s, .le_u, .ge_s, .ge_u]
def binOps : List IBinOp :=
  [.add, .sub, .mul, .div_s, .div_u, .rem_s, .rem_u, .and, .or, .xor, .shl, .shr_s, .shr_u, .rotl, .rotr]
def unOps : List IUnOp := [.clz, .ctz, .popcnt]

/-- Instructions without immediates or nesting, by opcode. -/
def simpleInstr (op : UInt8) : Option Instr :=
  let n := op.toNat
  match op with
  | 0x00 => some .unreachable
  | 0x01 => some .nop
  | 0x0f => some .return_
  | 0x1a => some .drop
  | 0x1b => some .select
  | 0x45 => some (.eqz .i32)
  | 0x50 => some (.eqz .i64)
  | 0xa7 => some .i32_wrap_i64
  | 0xac => some (.i64_extend_i32 true)
  | 0xad => some (.i64_extend_i32 false)
  | 0xc0 => some (.extend_s .i32 .w8)
  | 0xc1 => some (.extend_s .i32 .w16)
  | 0xc2 => some (.extend_s .i64 .w8)
  | 0xc3 => some (.extend_s .i64 .w16)
  | 0xc4 => some (.extend_s .i64 .w32)
  | _ =>
    if 0x46 ≤ n ∧ n ≤ 0x4f then (relOps[n - 0x46]?).map (.rel .i32)
    else if 0x51 ≤ n ∧ n ≤ 0x5a then (relOps[n - 0x51]?).map (.rel .i64)
    else if 0x67 ≤ n ∧ n ≤ 0x69 then (unOps[n - 0x67]?).map (.unop .i32)
    else if 0x6a ≤ n ∧ n ≤ 0x78 then (binOps[n - 0x6a]?).map (.binop .i32)
    else if 0x79 ≤ n ∧ n ≤ 0x7b then (unOps[n - 0x79]?).map (.unop .i64)
    else if 0x7c ≤ n ∧ n ≤ 0x8a then (binOps[n - 0x7c]?).map (.binop .i64)
    else none

/-- Loads (0x28–0x35, floats excluded) as (type, width, signed). -/
def loadKind (op : UInt8) : Option (ValType × Width × Bool) :=
  match op with
  | 0x28 => some (.i32, .w32, false)
  | 0x29 => some (.i64, .w64, false)
  | 0x2c => some (.i32, .w8, true)
  | 0x2d => some (.i32, .w8, false)
  | 0x2e => some (.i32, .w16, true)
  | 0x2f => some (.i32, .w16, false)
  | 0x30 => some (.i64, .w8, true)
  | 0x31 => some (.i64, .w8, false)
  | 0x32 => some (.i64, .w16, true)
  | 0x33 => some (.i64, .w16, false)
  | 0x34 => some (.i64, .w32, true)
  | 0x35 => some (.i64, .w32, false)
  | _ => none

def storeKind (op : UInt8) : Option (ValType × Width) :=
  match op with
  | 0x36 => some (.i32, .w32)
  | 0x37 => some (.i64, .w64)
  | 0x3a => some (.i32, .w8)
  | 0x3b => some (.i32, .w16)
  | 0x3c => some (.i64, .w8)
  | 0x3d => some (.i64, .w16)
  | 0x3e => some (.i64, .w32)
  | _ => none

/-- Parses instructions up to and including the terminating `end` (or `else`). -/
def instrs : Nat → P (List Instr × Term)
  | 0 => fail "nesting too deep"
  | fuel + 1 => do
    let mut acc : Array Instr := #[]
    -- Each iteration consumes at least one byte, so the input size bounds it.
    let bound ← read
    for _ in List.replicate (bound + 1) () do
      let op ← byte
      if op == 0x0b then return (acc.toList, .end_)
      if op == 0x05 then return (acc.toList, .else_)
      let i ← match op with
        | 0x02 => do
          let bt ← blockType
          let (body, t) ← instrs fuel
          if let .else_ := t then fail "else in block"
          pure (Instr.block bt body)
        | 0x03 => do
          let bt ← blockType
          let (body, t) ← instrs fuel
          if let .else_ := t then fail "else in loop"
          pure (Instr.loop bt body)
        | 0x04 => do
          let bt ← blockType
          let (thn, t) ← instrs fuel
          match t with
          | .end_ => pure (Instr.if_ bt thn [])
          | .else_ => do
            let (els, t') ← instrs fuel
            if let .else_ := t' then fail "double else"
            pure (Instr.if_ bt thn els)
        | 0x0c => pure (.br (← u32))
        | 0x0d => pure (.br_if (← u32))
        | 0x0e => do
          let ls ← vec u32
          pure (.br_table ls (← u32))
        | 0x10 => pure (.call (← u32))
        | 0x20 => pure (.local_get (← u32))
        | 0x21 => pure (.local_set (← u32))
        | 0x22 => pure (.local_tee (← u32))
        | 0x23 => pure (.global_get (← u32))
        | 0x24 => pure (.global_set (← u32))
        | 0x3f => do expectByte 0 "memory index"; pure .memory_size
        | 0x40 => do expectByte 0 "memory index"; pure .memory_grow
        | 0x41 => pure (.i32_const (toU32 (← sleb 32)))
        | 0x42 => pure (.i64_const (toU64 (← sleb 64)))
        | 0xfc => do
          match ← u32 with
          | 10 => do
            expectByte 0 "memory index"; expectByte 0 "memory index"
            pure .memory_copy
          | 11 => do expectByte 0 "memory index"; pure .memory_fill
          | sub => fail s!"unsupported 0xfc instruction {sub}"
        | _ =>
          if let some i := simpleInstr op then pure i
          else if let some (t, w, s) := loadKind op then pure (.load t w s (← memArg))
          else if let some (t, w) := storeKind op then pure (.store t w (← memArg))
          else fail s!"unsupported opcode {op}"
      acc := acc.push i
    fail "instruction sequence does not terminate"

/-- A constant expression `t.const v; end`. -/
def constExpr : P Instr := do
  match ← instrs 2 with
  | ([i@(.i32_const _)], .end_) => return i
  | ([i@(.i64_const _)], .end_) => return i
  | _ => fail "unsupported constant expression"

def funcType : P FuncType := do
  expectByte 0x60 "function type"
  let ps ← vec valType
  let rs ← vec valType
  return { params := ps, results := rs }

def import_ : P Import := do
  let m ← name
  let n ← name
  expectByte 0x00 "function import"
  return { module := m, name := n, typeIdx := ← u32 }

def limits : P Limits := do
  match ← byte with
  | 0x00 => return { min := ← u32, max := none }
  | 0x01 => do
    let mn ← u32
    return { min := mn, max := some (← u32) }
  | _ => fail "invalid limits"

def global_ : P Global := do
  let t ← valType
  let mut_ ← match ← byte with
    | 0 => pure false
    | 1 => pure true
    | _ => fail "invalid mutability"
  return { type := t, mutable := mut_, init := ← constExpr }

def export_ : P Export := do
  let n ← name
  let d ← match ← byte with
    | 0 => pure (ExportDesc.func (← u32))
    | 1 => pure (ExportDesc.table (← u32))
    | 2 => pure (ExportDesc.mem (← u32))
    | 3 => pure (ExportDesc.global (← u32))
    | _ => fail "invalid export"
  return { name := n, desc := d }

/-- A code entry: size, compressed locals, body.  Checks the size. -/
def code : P (List ValType × List Instr) := do
  let size ← u32
  let start ← pos
  let groups ← vec (do let n ← u32; let t ← valType; pure (n, t))
  let locals := groups.flatMap fun (n, t) => List.replicate n t
  let (body, t) ← instrs (← read)
  if let .else_ := t then fail "else at function level"
  unless (← pos) == start + size do fail "code entry size mismatch"
  return (locals, body)

def data_ : P Data := do
  unless (← u32) == 0 do fail "only active data segments for memory 0 are supported"
  let off ← match ← constExpr with
    | .i32_const v => pure v.toNat
    | _ => fail "data offset must be i32.const"
  let n ← u32
  return { offset := off, bytes := ← bytesN n }

structure Sections where
  types : List FuncType := []
  imports : List Import := []
  funcTypes : List Nat := []
  mems : List Limits := []
  globals : List Global := []
  exports : List Export := []
  codes : List (List ValType × List Instr) := []
  datas : List Data := []

def module : P Module := do
  for b in [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] do
    expectByte b "magic/version"
  let mut s : Sections := {}
  let mut lastId := 0
  let bound ← read
  for _ in List.replicate bound () do
    if (← pos) ≥ bound then break
    let id ← byte
    let size ← u32
    let start ← pos
    -- Non-custom sections must appear in order; datacount (12) sits between
    -- import..export and code.
    let order := fun (i : Nat) => if i == 12 then 9 else if i ≥ 10 then i + 1 else i
    if id != 0 then
      unless order id.toNat > lastId do fail s!"section {id} out of order"
      lastId := order id.toNat
    match id with
    | 0 => skipTo (start + size)  -- custom section: skipped
    | 1 => s := { s with types := ← vec funcType }
    | 2 => s := { s with imports := ← vec import_ }
    | 3 => s := { s with funcTypes := ← vec u32 }
    | 5 => s := { s with mems := ← vec limits }
    | 6 => s := { s with globals := ← vec global_ }
    | 7 => s := { s with exports := ← vec export_ }
    | 10 => s := { s with codes := ← vec code }
    | 11 => s := { s with datas := ← vec data_ }
    | 12 => discard u32
    | _ => fail s!"unsupported section {id}"
    unless (← pos) == start + size do fail s!"section {id} size mismatch"
  unless s.funcTypes.length == s.codes.length do fail "function/code count mismatch"
  let funcs := (s.funcTypes.zip s.codes).map fun (t, (ls, b)) =>
    { typeIdx := t, locals := ls, body := b : Func }
  return { types := s.types, imports := s.imports, funcs, mems := s.mems,
           globals := s.globals, exports := s.exports, datas := s.datas }

end Decode

def decodeModule (bs : ByteArray) : Except String Module :=
  match (Decode.module.run bs.size).run (bs.data.toList, 0) with
  | .ok (m, (_, pos)) => if pos == bs.size then .ok m else .error "trailing bytes"
  | .error e => .error e

end Wasm
