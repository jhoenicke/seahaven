import Wasm.Numerics

/-!
# WebAssembly execution semantics

A definitional interpreter for the subset in `Syntax.lean`, following the
reduction rules of spec chapter 4, written as a big-step function with fuel.

* `Res.fuel` means the fuel ran out.  The fuel argument decreases on every
  instruction, so "the program terminates with result `r`" is
  `∃ fuel, execList fuel … = .ok r`; more fuel never changes an `ok` or
  `trap` result.
* The module is assumed to be valid (it passes `wasm-validate`), so the stack
  always has the right shape; an ill-typed situation is reported as a trap
  with an `"invalid: …"` message instead of being ruled out by typing.
* Imported functions are executed by the embedder's `Host.call`, which sees
  and may change the store, including a host-specific part `σ`.

The value stack is a list with the top of the stack at its head.
-/

namespace Wasm

inductive Val where
  | i32 (v : BitVec 32)
  | i64 (v : BitVec 64)
  deriving Repr, BEq, DecidableEq, Inhabited

def ValType.default : ValType → Val
  | .i32 => .i32 0
  | .i64 => .i64 0

inductive Res (α : Type) where
  | ok (a : α)
  | trap (msg : String)
  | fuel
  deriving Repr, Inhabited

instance : Monad Res where
  pure := .ok
  bind r f := match r with
    | .ok a => f a
    | .trap m => .trap m
    | .fuel => .fuel

def Res.ofOption {α} (o : Option α) (msg : String) : Res α :=
  match o with
  | some a => .ok a
  | none => .trap msg

def pageSize : Nat := 65536

structure Store (σ : Type) where
  mem     : ByteArray
  memMax  : Option Nat         -- in pages
  globals : Array Val
  host    : σ

/-- How an instruction sequence was left. -/
inductive Signal where
  | normal
  | br (depth : Nat)
  | ret
  deriving Repr, BEq, DecidableEq, Inhabited

structure Cfg (σ : Type) where
  store  : Store σ
  locals : List Val
  stack  : List Val

structure Host (σ : Type) where
  call : Nat → List Val → Store σ → Res (List Val × Store σ)

structure Env (σ : Type) where
  module : Module
  host   : Host σ

/-! ## Memory access -/

/-- Little-endian read of `len` bytes (most significant byte first). -/
def readLE (mem : ByteArray) (addr len : Nat) : Nat :=
  go len 0
where
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc * 256 + (mem.get! (addr + k)).toNat)

def writeLE (mem : ByteArray) (addr len v : Nat) : ByteArray :=
  go len mem
where
  go : Nat → ByteArray → ByteArray
    | 0, m => m
    | k + 1, m => go k (m.set! (addr + k) (UInt8.ofNat (v >>> (8 * k))))

def fillBytes (mem : ByteArray) (addr len : Nat) (b : UInt8) : ByteArray :=
  go len mem
where
  go : Nat → ByteArray → ByteArray
    | 0, m => m
    | k + 1, m => go k (m.set! (addr + k) b)

/-- `memory.copy`: the source bytes are read before any is written, so
overlapping ranges behave like `memmove`. -/
def copyBytes (mem : ByteArray) (dst src len : Nat) : ByteArray :=
  let bytes := mem.extract src (src + len)
  bytes.copySlice 0 mem dst len

/-- Effective address of a load/store, or `none` if out of bounds. -/
def effAddr (mem : ByteArray) (base : BitVec 32) (m : MemArg) (w : Width) : Option Nat :=
  let ea := base.toNat + m.offset
  if ea + w.bytes ≤ mem.size then some ea else none

/-! ## Stack helpers -/

def pop1 (s : List Val) : Res (Val × List Val) :=
  match s with
  | v :: s => .ok (v, s)
  | [] => .trap "invalid: stack underflow"

def popI32 (s : List Val) : Res (BitVec 32 × List Val) :=
  match s with
  | .i32 v :: s => .ok (v, s)
  | _ => .trap "invalid: expected i32"

def popI64 (s : List Val) : Res (BitVec 64 × List Val) :=
  match s with
  | .i64 v :: s => .ok (v, s)
  | _ => .trap "invalid: expected i64"

def boolVal (b : Bool) : Val := .i32 (if b then 1 else 0)

/-- Parameter and result arity of a block type. -/
def Module.blockArity (m : Module) : BlockType → Nat × Nat
  | .empty => (0, 0)
  | .val _ => (0, 1)
  | .idx i => match m.types[i]? with
    | some ft => (ft.params.length, ft.results.length)
    | none => (0, 0)

/-! ## Instructions without control flow -/

/-- Numeric and parametric instructions: a pure function of the stack. -/
def execNumeric (i : Instr) (s : List Val) : Res (List Val) := do
  match i with
  | .drop => let (_, s) ← pop1 s; pure s
  | .select => do
    let (c, s) ← popI32 s
    let (v2, s) ← pop1 s
    let (v1, s) ← pop1 s
    pure ((if c ≠ 0 then v1 else v2) :: s)
  | .i32_const v => pure (.i32 v.toBitVec :: s)
  | .i64_const v => pure (.i64 v.toBitVec :: s)
  | .eqz .i32 => let (a, s) ← popI32 s; pure (boolVal (a == 0) :: s)
  | .eqz .i64 => let (a, s) ← popI64 s; pure (boolVal (a == 0) :: s)
  | .rel .i32 op => do
    let (b, s) ← popI32 s; let (a, s) ← popI32 s
    pure (boolVal (Num.relop op a b) :: s)
  | .rel .i64 op => do
    let (b, s) ← popI64 s; let (a, s) ← popI64 s
    pure (boolVal (Num.relop op a b) :: s)
  | .unop .i32 op => let (a, s) ← popI32 s; pure (.i32 (Num.unop op a) :: s)
  | .unop .i64 op => let (a, s) ← popI64 s; pure (.i64 (Num.unop op a) :: s)
  | .binop .i32 op => do
    let (b, s) ← popI32 s; let (a, s) ← popI32 s
    let r ← Res.ofOption (Num.binop op a b) "integer divide by zero or overflow"
    pure (.i32 r :: s)
  | .binop .i64 op => do
    let (b, s) ← popI64 s; let (a, s) ← popI64 s
    let r ← Res.ofOption (Num.binop op a b) "integer divide by zero or overflow"
    pure (.i64 r :: s)
  | .i32_wrap_i64 => let (a, s) ← popI64 s; pure (.i32 (a.setWidth 32) :: s)
  | .i64_extend_i32 signed => do
    let (a, s) ← popI32 s
    pure (.i64 (if signed then a.signExtend 64 else a.setWidth 64) :: s)
  | .extend_s .i32 w => let (a, s) ← popI32 s; pure (.i32 (Num.extendS (8 * w.bytes) a) :: s)
  | .extend_s .i64 w => let (a, s) ← popI64 s; pure (.i64 (Num.extendS (8 * w.bytes) a) :: s)
  | _ => .trap "invalid: not a numeric instruction"

/-- Memory instructions. -/
def execMemory {σ} (i : Instr) (st : Store σ) (s : List Val) : Res (Store σ × List Val) := do
  match i with
  | .load t w signed m => do
    let (base, s) ← popI32 s
    let ea ← Res.ofOption (effAddr st.mem base m w) "out of bounds memory access"
    let raw := readLE st.mem ea w.bytes
    let v : Val := match t with
      | .i32 => let x := BitVec.ofNat 32 raw
                .i32 (if signed then Num.extendS (8 * w.bytes) x else x)
      | .i64 => let x := BitVec.ofNat 64 raw
                .i64 (if signed then Num.extendS (8 * w.bytes) x else x)
    pure (st, v :: s)
  | .store t w m => do
    let (v, s) ← pop1 s
    let raw ← match t, v with
      | .i32, .i32 x => pure x.toNat
      | .i64, .i64 x => pure x.toNat
      | _, _ => Res.trap "invalid: store type mismatch"
    let (base, s) ← popI32 s
    let ea ← Res.ofOption (effAddr st.mem base m w) "out of bounds memory access"
    pure ({ st with mem := writeLE st.mem ea w.bytes raw }, s)
  | .memory_size => pure (st, .i32 (BitVec.ofNat 32 (st.mem.size / pageSize)) :: s)
  | .memory_grow => do
    let (n, s) ← popI32 s
    let old := st.mem.size / pageSize
    let new := old + n.toNat
    -- Growing beyond the maximum (or 4 GiB) fails with -1.
    if new ≤ st.memMax.getD 65536 ∧ new ≤ 65536 then
      let mem := st.mem ++ ByteArray.mk (Array.replicate (n.toNat * pageSize) 0)
      pure ({ st with mem }, .i32 (BitVec.ofNat 32 old) :: s)
    else
      pure (st, .i32 (BitVec.allOnes 32) :: s)
  | .memory_fill => do
    let (n, s) ← popI32 s
    let (val, s) ← popI32 s
    let (d, s) ← popI32 s
    if d.toNat + n.toNat > st.mem.size then Res.trap "out of bounds memory access"
    else pure ({ st with mem := fillBytes st.mem d.toNat n.toNat (UInt8.ofNat val.toNat) }, s)
  | .memory_copy => do
    let (n, s) ← popI32 s
    let (src, s) ← popI32 s
    let (d, s) ← popI32 s
    if src.toNat + n.toNat > st.mem.size ∨ d.toNat + n.toNat > st.mem.size then
      Res.trap "out of bounds memory access"
    else pure ({ st with mem := copyBytes st.mem d.toNat src.toNat n.toNat }, s)
  | _ => .trap "invalid: not a memory instruction"

/-! ## The interpreter -/

/-- Is `i` a control instruction (handled by `execInstr` itself)? -/
def Instr.isControl : Instr → Bool
  | .block .. | .loop .. | .if_ .. | .br _ | .br_if _ | .br_table .. | .return_ | .call _ => true
  | _ => false

/-- The instructions that neither branch nor call: one step on the
configuration.  `none` for control instructions. -/
def execSimple {σ} (i : Instr) (c : Cfg σ) : Option (Res (Cfg σ)) :=
  match i with
  | .block .. | .loop .. | .if_ .. | .br _ | .br_if _ | .br_table .. | .return_ | .call _ => none
  | .unreachable => some (.trap "unreachable")
  | .nop => some (.ok c)
  | .local_get x => some do
    let v ← Res.ofOption c.locals[x]? "invalid: unknown local"
    pure { c with stack := v :: c.stack }
  | .local_set x => some do
    let (v, s) ← pop1 c.stack
    if x < c.locals.length then pure { c with locals := c.locals.set x v, stack := s }
    else .trap "invalid: unknown local"
  | .local_tee x => some do
    let (v, _) ← pop1 c.stack
    if x < c.locals.length then pure { c with locals := c.locals.set x v }
    else .trap "invalid: unknown local"
  | .global_get x => some do
    let v ← Res.ofOption c.store.globals[x]? "invalid: unknown global"
    pure { c with stack := v :: c.stack }
  | .global_set x => some do
    let (v, s) ← pop1 c.stack
    if x < c.store.globals.size then
      pure { c with store := { c.store with globals := c.store.globals.set! x v }, stack := s }
    else .trap "invalid: unknown global"
  | .load .. | .store .. | .memory_size | .memory_grow | .memory_fill | .memory_copy => some do
    let (store, s) ← execMemory i c.store c.stack
    pure { c with store, stack := s }
  | i => some do
    let s ← execNumeric i c.stack
    pure { c with stack := s }

mutual

def execList {σ} (env : Env σ) : Nat → List Instr → Cfg σ → Res (Signal × Cfg σ)
  | 0, _, _ => .fuel
  | _ + 1, [], c => .ok (.normal, c)
  | f + 1, i :: is, c => do
    let (sig, c) ← execInstr env f i c
    match sig with
    | .normal => execList env f is c
    | sig => pure (sig, c)

def execInstr {σ} (env : Env σ) : Nat → Instr → Cfg σ → Res (Signal × Cfg σ)
  | 0, _, _ => .fuel
  | f + 1, i, c =>
    match i with
    | .block bt body => do
      -- The label's arity is the result arity: a branch to it keeps the top
      -- `nr` values.
      let (np, nr) := env.module.blockArity bt
      let outer := c.stack.drop np
      let (sig, c') ← execList env f body { c with stack := c.stack.take np }
      match sig with
      | .normal => pure (.normal, { c' with stack := c'.stack ++ outer })
      | .br 0 => pure (.normal, { c' with stack := c'.stack.take nr ++ outer })
      | .br (k + 1) => pure (.br k, { c' with stack := c'.stack ++ outer })
      | .ret => pure (.ret, { c' with stack := c'.stack ++ outer })
    | .loop bt body => do
      -- The label's arity is the parameter arity: a branch to it re-runs the
      -- loop with the top `np` values.
      let (np, _) := env.module.blockArity bt
      let outer := c.stack.drop np
      let (sig, c') ← execList env f body { c with stack := c.stack.take np }
      match sig with
      | .normal => pure (.normal, { c' with stack := c'.stack ++ outer })
      | .br 0 => execInstr env f (.loop bt body) { c' with stack := c'.stack.take np ++ outer }
      | .br (k + 1) => pure (.br k, { c' with stack := c'.stack ++ outer })
      | .ret => pure (.ret, { c' with stack := c'.stack ++ outer })
    | .if_ bt thn els => do
      let (v, s) ← popI32 c.stack
      execInstr env f (.block bt (if v ≠ 0 then thn else els)) { c with stack := s }
    | .br l => pure (.br l, c)
    | .br_if l => do
      let (v, s) ← popI32 c.stack
      pure (if v ≠ 0 then .br l else .normal, { c with stack := s })
    | .br_table ls d => do
      let (v, s) ← popI32 c.stack
      pure (.br (ls[v.toNat]?.getD d), { c with stack := s })
    | .return_ => pure (.ret, c)
    | .call fi => do
      let ft ← Res.ofOption (env.module.funcType? fi) "invalid: unknown function"
      let np := ft.params.length
      let args := (c.stack.take np).reverse
      let (res, store) ← invoke env f fi args c.store
      pure (.normal, { c with store, stack := res.reverse ++ c.stack.drop np })
    | i =>
      match execSimple i c with
      | some r => do let c ← r; pure (.normal, c)
      | none => .trap "invalid: control instruction"

/-- Call function `fi` (in the function index space) with `args` in parameter
order; returns the results in order. -/
def invoke {σ} (env : Env σ) : Nat → Nat → List Val → Store σ → Res (List Val × Store σ)
  | 0, _, _, _ => .fuel
  | f + 1, fi, args, store => do
    let nimp := env.module.imports.length
    if fi < nimp then
      env.host.call fi args store
    else
      let func ← Res.ofOption env.module.funcs[fi - nimp]? "invalid: unknown function"
      let ft ← Res.ofOption env.module.types[func.typeIdx]? "invalid: unknown type"
      let locals := args ++ func.locals.map ValType.default
      let (_, c) ← execList env f func.body { store, locals, stack := [] }
      -- Falling off the end, `return`, and a branch to the function's own
      -- label all return the top `results` values.
      pure ((c.stack.take ft.results.length).reverse, c.store)

end

/-! ## Instantiation -/

def evalConst : Instr → Option Val
  | .i32_const v => some (.i32 v.toBitVec)
  | .i64_const v => some (.i64 v.toBitVec)
  | _ => none

/-- The store after instantiating the module: memory 0 zero-filled with its
minimum size, data segments copied in, globals initialized.  The start
function is not supported (the solver module has none). -/
def instantiate {σ} (m : Module) (host : σ) : Except String (Store σ) := do
  let lim ← match m.mems with
    | [l] => pure l
    | _ => throw "expected exactly one memory"
  let mut mem := ByteArray.mk (Array.replicate (lim.min * pageSize) 0)
  for d in m.datas do
    if d.offset + d.bytes.length > mem.size then throw "data segment out of bounds"
    mem := (ByteArray.mk d.bytes.toArray).copySlice 0 mem d.offset d.bytes.length
  let globals ← m.globals.mapM fun g => match evalConst g.init with
    | some v => pure v
    | none => throw "unsupported global initializer"
  return { mem, memMax := lim.max, globals := globals.toArray, host }

def Module.exportedFunc? (m : Module) (n : String) : Option Nat :=
  m.exports.findSome? fun e => match e.desc with
    | .func i => if e.name == n then some i else none
    | _ => none

end Wasm
