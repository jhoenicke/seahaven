import Wasm.Decode
open Wasm

/-! Prints the decoded function bodies of a module as Lean terms, for
`lean/Seahaven/Wasm/SolverCode.lean`. -/

def vt : ValType → String
  | .i32 => ".i32" | .i64 => ".i64"

def bt : BlockType → String
  | .empty => ".empty" | .val t => s!"(.val {vt t})" | .idx i => s!"(.idx {i})"

def ma (m : MemArg) : String := s!"⟨{m.align}, {m.offset}⟩"

def wd : Width → String
  | .w8 => ".w8" | .w16 => ".w16" | .w32 => ".w32" | .w64 => ".w64"

def un : IUnOp → String
  | .clz => ".clz" | .ctz => ".ctz" | .popcnt => ".popcnt"
def bin : IBinOp → String
  | .add => ".add" | .sub => ".sub" | .mul => ".mul" | .div_s => ".div_s" | .div_u => ".div_u"
  | .rem_s => ".rem_s" | .rem_u => ".rem_u" | .and => ".and" | .or => ".or" | .xor => ".xor"
  | .shl => ".shl" | .shr_s => ".shr_s" | .shr_u => ".shr_u" | .rotl => ".rotl" | .rotr => ".rotr"
def rel : IRelOp → String
  | .eq => ".eq" | .ne => ".ne" | .lt_s => ".lt_s" | .lt_u => ".lt_u" | .gt_s => ".gt_s"
  | .gt_u => ".gt_u" | .le_s => ".le_s" | .le_u => ".le_u" | .ge_s => ".ge_s" | .ge_u => ".ge_u"

mutual
partial def instr (ind : String) : Instr → String
  | .unreachable => ".unreachable" | .nop => ".nop" | .drop => ".drop" | .select => ".select"
  | .return_ => ".return_"
  | .block b body => s!".block {bt b} {list (ind ++ "  ") body}"
  | .loop b body => s!".loop {bt b} {list (ind ++ "  ") body}"
  | .if_ b t e => s!".if_ {bt b} {list (ind ++ "  ") t} {list (ind ++ "  ") e}"
  | .br l => s!".br {l}" | .br_if l => s!".br_if {l}"
  | .br_table ls d => s!".br_table {ls} {d}"
  | .call f => s!".call {f}"
  | .local_get i => s!".local_get {i}" | .local_set i => s!".local_set {i}"
  | .local_tee i => s!".local_tee {i}" | .global_get i => s!".global_get {i}"
  | .global_set i => s!".global_set {i}"
  | .load t w s m => s!".load {vt t} {wd w} {s} {ma m}"
  | .store t w m => s!".store {vt t} {wd w} {ma m}"
  | .memory_size => ".memory_size" | .memory_grow => ".memory_grow"
  | .memory_copy => ".memory_copy" | .memory_fill => ".memory_fill"
  | .i32_const v => s!".i32_const {v}" | .i64_const v => s!".i64_const {v}"
  | .eqz t => s!".eqz {vt t}"
  | .rel t o => s!".rel {vt t} {rel o}"
  | .unop t o => s!".unop {vt t} {un o}"
  | .binop t o => s!".binop {vt t} {bin o}"
  | .i32_wrap_i64 => ".i32_wrap_i64"
  | .i64_extend_i32 s => s!".i64_extend_i32 {s}"
  | .extend_s t w => s!".extend_s {vt t} {wd w}"

partial def list (ind : String) : List Instr → String
  | [] => "[]"
  | is => "[\n" ++ String.intercalate ",\n" (is.map fun i => ind ++ "  " ++ instr ind i) ++ "]"
end

def main (args : List String) : IO Unit := do
  let bs ← IO.FS.readBinFile "../static/solver.wasm"
  let .ok m := decodeModule bs | throw (IO.userError "decode failed")
  for a in args do
    let k := a.toNat!
    let f := m.funcs[k]!
    IO.println s!"/-- Function {k + m.imports.length} (type {f.typeIdx}). -/"
    IO.println s!"def func{k + m.imports.length} : Func where"
    IO.println s!"  typeIdx := {f.typeIdx}"
    IO.println s!"  locals := [{String.intercalate ", " (f.locals.map vt)}]"
    IO.println s!"  body := {list "  " f.body}"
    IO.println ""
