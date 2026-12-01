import Wasm.Syntax

/-!
# WebAssembly binary encoder (untrusted)

Writes a `Module` in the binary format, for the subset `Decode.lean` reads.  The encoder is
not part of the trusted base: what is verified is the module the trusted decoder makes of the
written bytes, and `decodeModule (encodeModule m) = .ok m` is checked for the solver module.
-/

namespace Wasm.Encode

def uleb (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat (n % 128 + 128) :: uleb (n / 128)
termination_by n
decreasing_by omega

def sleb (i : Int) : List UInt8 :=
  let b := i % 128            -- 0 ≤ b < 128
  let rest := (i - b) / 128   -- arithmetic shift
  let signBit := b ≥ 64
  if (rest = 0 ∧ ¬ signBit) ∨ (rest = -1 ∧ signBit) then [UInt8.ofNat b.toNat]
  else UInt8.ofNat (b.toNat + 128) :: sleb rest
termination_by i.natAbs
decreasing_by omega

/-- A vector: its length, then the elements. -/
def vec {α} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  uleb xs.length ++ xs.flatMap f

def name (s : String) : List UInt8 := vec (fun b => [b]) s.toUTF8.toList

def valType : ValType → UInt8
  | .i32 => 0x7f | .i64 => 0x7e

def blockType : BlockType → List UInt8
  | .empty => [0x40]
  | .val t => [valType t]
  | .idx i => sleb i

def memArg (m : MemArg) : List UInt8 := uleb m.align ++ uleb m.offset

def relOp : IRelOp → Nat
  | .eq => 0 | .ne => 1 | .lt_s => 2 | .lt_u => 3 | .gt_s => 4
  | .gt_u => 5 | .le_s => 6 | .le_u => 7 | .ge_s => 8 | .ge_u => 9

def binOp : IBinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div_s => 3 | .div_u => 4 | .rem_s => 5 | .rem_u => 6
  | .and => 7 | .or => 8 | .xor => 9 | .shl => 10 | .shr_s => 11 | .shr_u => 12
  | .rotl => 13 | .rotr => 14

def unOp : IUnOp → Nat
  | .clz => 0 | .ctz => 1 | .popcnt => 2

def loadOp : ValType → Width → Bool → UInt8
  | .i32, .w32, _ => 0x28 | .i64, .w64, _ => 0x29
  | .i32, .w8, true => 0x2c | .i32, .w8, false => 0x2d
  | .i32, .w16, true => 0x2e | .i32, .w16, false => 0x2f
  | .i64, .w8, true => 0x30 | .i64, .w8, false => 0x31
  | .i64, .w16, true => 0x32 | .i64, .w16, false => 0x33
  | .i64, .w32, true => 0x34 | .i64, .w32, false => 0x35
  | _, _, _ => 0x00  -- not encodable (i32.load64); never generated

def storeOp : ValType → Width → UInt8
  | .i32, .w32 => 0x36 | .i64, .w64 => 0x37
  | .i32, .w8 => 0x3a | .i32, .w16 => 0x3b
  | .i64, .w8 => 0x3c | .i64, .w16 => 0x3d | .i64, .w32 => 0x3e
  | _, _ => 0x00

def signed32 (v : UInt32) : Int := if v.toNat < 2^31 then v.toNat else v.toNat - 2^32
def signed64 (v : UInt64) : Int := if v.toNat < 2^63 then v.toNat else v.toNat - 2^64

mutual
def instr : Instr → List UInt8
  | .unreachable => [0x00]
  | .nop => [0x01]
  | .block bt body => 0x02 :: blockType bt ++ instrs body ++ [0x0b]
  | .loop bt body => 0x03 :: blockType bt ++ instrs body ++ [0x0b]
  | .if_ bt thn els =>
    0x04 :: blockType bt ++ instrs thn ++
      (if els.isEmpty then [] else 0x05 :: instrs els) ++ [0x0b]
  | .br l => 0x0c :: uleb l
  | .br_if l => 0x0d :: uleb l
  | .br_table ls d => 0x0e :: vec uleb ls ++ uleb d
  | .return_ => [0x0f]
  | .call f => 0x10 :: uleb f
  | .drop => [0x1a]
  | .select => [0x1b]
  | .local_get i => 0x20 :: uleb i
  | .local_set i => 0x21 :: uleb i
  | .local_tee i => 0x22 :: uleb i
  | .global_get i => 0x23 :: uleb i
  | .global_set i => 0x24 :: uleb i
  | .load t w s m => loadOp t w s :: memArg m
  | .store t w m => storeOp t w :: memArg m
  | .memory_size => [0x3f, 0x00]
  | .memory_grow => [0x40, 0x00]
  | .memory_copy => [0xfc, 0x0a, 0x00, 0x00]
  | .memory_fill => [0xfc, 0x0b, 0x00]
  | .i32_const v => 0x41 :: sleb (signed32 v)
  | .i64_const v => 0x42 :: sleb (signed64 v)
  | .eqz .i32 => [0x45]
  | .eqz .i64 => [0x50]
  | .rel .i32 op => [UInt8.ofNat (0x46 + relOp op)]
  | .rel .i64 op => [UInt8.ofNat (0x51 + relOp op)]
  | .unop .i32 op => [UInt8.ofNat (0x67 + unOp op)]
  | .unop .i64 op => [UInt8.ofNat (0x79 + unOp op)]
  | .binop .i32 op => [UInt8.ofNat (0x6a + binOp op)]
  | .binop .i64 op => [UInt8.ofNat (0x7c + binOp op)]
  | .i32_wrap_i64 => [0xa7]
  | .i64_extend_i32 true => [0xac]
  | .i64_extend_i32 false => [0xad]
  | .extend_s .i32 .w8 => [0xc0]
  | .extend_s .i32 .w16 => [0xc1]
  | .extend_s .i64 .w8 => [0xc2]
  | .extend_s .i64 .w16 => [0xc3]
  | .extend_s .i64 .w32 => [0xc4]
  | .extend_s _ _ => [0x00]
def instrs : List Instr → List UInt8
  | [] => []
  | i :: is => instr i ++ instrs is
end

def funcType (t : FuncType) : List UInt8 :=
  0x60 :: vec (fun v => [valType v]) t.params ++ vec (fun v => [valType v]) t.results

/-- Run-length groups of equal local types. -/
def localGroups : List ValType → List (Nat × ValType)
  | [] => []
  | t :: ts =>
    match localGroups ts with
    | (n, t') :: gs => if t == t' then (n + 1, t) :: gs else (1, t) :: (n, t') :: gs
    | [] => [(1, t)]

def code (f : Func) : List UInt8 :=
  let body := vec (fun (n, t) => uleb n ++ [valType t]) (localGroups f.locals) ++
    instrs f.body ++ [0x0b]
  uleb body.length ++ body

def limits (l : Limits) : List UInt8 :=
  match l.max with
  | none => 0x00 :: uleb l.min
  | some mx => 0x01 :: uleb l.min ++ uleb mx

def global_ (g : Global) : List UInt8 :=
  valType g.type :: (if g.mutable then 1 else 0) :: instr g.init ++ [0x0b]

def export_ (e : Export) : List UInt8 :=
  name e.name ++ match e.desc with
    | .func i => 0x00 :: uleb i
    | .table i => 0x01 :: uleb i
    | .mem i => 0x02 :: uleb i
    | .global i => 0x03 :: uleb i

def import_ (i : Import) : List UInt8 :=
  name i.module ++ name i.name ++ 0x00 :: uleb i.typeIdx

def data_ (d : Data) : List UInt8 :=
  0x00 :: instr (.i32_const (UInt32.ofNat d.offset)) ++ [0x0b] ++ vec (fun b => [b]) d.bytes

/-- A section, omitted when it has no entries. -/
def section_ (id : UInt8) (entries : Nat) (content : List UInt8) : List UInt8 :=
  if entries = 0 then [] else id :: uleb content.length ++ content

def module (m : Module) : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ++
  section_ 1 m.types.length (vec funcType m.types) ++
  section_ 2 m.imports.length (vec import_ m.imports) ++
  section_ 3 m.funcs.length (vec (uleb ·.typeIdx) m.funcs) ++
  section_ 5 m.mems.length (vec limits m.mems) ++
  section_ 6 m.globals.length (vec global_ m.globals) ++
  section_ 7 m.exports.length (vec export_ m.exports) ++
  section_ 10 m.funcs.length (vec code m.funcs) ++
  section_ 11 m.datas.length (vec data_ m.datas)

end Wasm.Encode

def Wasm.encodeModule (m : Wasm.Module) : ByteArray := ⟨(Wasm.Encode.module m).toArray⟩
