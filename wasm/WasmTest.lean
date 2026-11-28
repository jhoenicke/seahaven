import Wasm.Decode
import Seahaven.Wasm.Emscripten
import Seahaven.Solver
import Seahaven.Wasm.SolverLayout
open Wasm

/-- Instructions as `wasm2wat` prints them, one per line (with `end`/`else`). -/
partial def countInstrs : List Instr → Nat
  | [] => 0
  | i :: is => (match i with
    | .block _ b | .loop _ b => 2 + countInstrs b
    | .if_ _ t e => 2 + countInstrs t + (if e.isEmpty then 0 else 1 + countInstrs e)
    | _ => 1) + countInstrs is

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

def shuffle (seed : Nat) : List UInt8 := Id.run do
  let mut a : Array UInt8 := (Array.range 52).map (fun i => UInt8.ofNat (i + 1))
  let mut s := seed
  for k in [0:51] do
    let i := 51 - k
    s := lcg s
    let j := (s >>> 33) % (i + 1)
    a := a.swapIfInBounds i j
  return a.toList

def leanSolve (deal stacks : List UInt8) : Option UInt8 :=
  if h1 : deal.toArray.size = 52 then
    if h2 : stacks.toArray.size = 11 then
      match (do Solver.initcard ⟨deal.toArray, h1⟩; Solver.solve ⟨stacks.toArray, h2⟩).run Solver.emptyGlobals with
      | .ok r _ => some r
      | .error _ _ => none
    else none
  else none

def wasmSolve (m : Module) (st : Store Emscripten.HostState) (deal stacks : List UInt8) :
    Except String (List UInt8 × Store Emscripten.HostState) :=
  let fuel := 10^15
  match Emscripten.message m fuel "e" deal st with
  | .ok st => match Emscripten.message m fuel "f" stacks st with
    | .ok st => match st.host.responses with
      | r :: _ => .ok (r, st)
      | [] => .error "no response"
    | .trap msg => .error s!"solve trapped: {msg}"
    | .fuel => .error "solve out of fuel"
  | .trap msg => .error s!"initcard trapped: {msg}"
  | .fuel => .error "initcard out of fuel"

open SolverLayout in
/-- Executable check of `SolverLayout.TablesAt` on a memory image. -/
def tablesOk (mem : ByteArray) : Bool := Id.run do
  let mut ok := true
  for i in [0:16] do
    ok := ok && u8 mem (bits2grlexAddr + i) == (Solver.bits2grlex.toArray.getD i 0).toNat
    ok := ok && u8 mem (grlex2bitsAddr + i) == (Solver.grlex2bits.toArray.getD i 0).toNat
  for i in [0:11] do
    let c := Solver.closureInfos.toArray.getD i ⟨0, 0, 0⟩
    ok := ok && u8 mem (closureInfosAddr + 3*i) == c.shiftValue.toNat
      && u8 mem (closureInfosAddr + 3*i+1) == c.numBits.toNat
      && u8 mem (closureInfosAddr + 3*i+2) == c.offset.toNat
  for i in [0:100] do
    ok := ok && u16 mem (subsetTableAddr + 2*i) == (Solver.subsetTable.toArray.getD i 0).toNat
    ok := ok && u8 mem (componentTableAddr + i) == (Solver.componentTable.toArray.getD i 0).toNat
  for i in [0:10] do
    ok := ok && u32 mem (pileHashesAddr + 4*i) == (Solver.pileHashes.toArray.getD i 0).toNat
  for i in [0:4] do
    ok := ok && u16 mem (kingOnPileMapAddr + 2*i) == (Solver.kingOnPileMap.toArray.getD i 0).toNat
  return ok

def main (args : List String) : IO UInt32 := do
  let n := (args.headD "20").toNat!
  let bs ← IO.FS.readBinFile "../static/solver.wasm"
  let m ← match decodeModule bs with
    | .error e => throw (IO.userError s!"decode error: {e}")
    | .ok m => pure m
  IO.println s!"decoded: {m.funcs.length} functions, instruction lines per function: {m.funcs.map (countInstrs ·.body)}"
  let mut st ← match instantiate m ({} : Emscripten.HostState) with
    | .error e => throw (IO.userError e)
    | .ok st => pure st
  IO.println s!"constant tables at the expected addresses: {tablesOk st.mem}"
  let sample : List UInt8 := [8,14,20,48,51,36,52,18,30,19,24,3,10,22,1,31,26,28,45,9,15,35,7,46,40,33,38,23,4,29,5,17,44,37,11,43,50,13,47,34,6,12,2,32,41,49,39,25,16,27,42,21]
  let tests : List (List UInt8 × List UInt8) :=
    ([(sample, [1,5,1,4,0,0,0,5,5,4,14]), (sample, [5,5,5,5,5,5,5,5,5,5,0])] : List (List UInt8 × List UInt8)) ++
    ((List.range n).map fun i => (shuffle (i + 1), ([5,5,5,5,5,5,5,5,5,5,0] : List UInt8))) ++
    -- Arbitrary mid-game positions: random depths 0..5 and king bitmap.
    ((List.range n).map fun i =>
      let r := lcg (lcg (i + 1000))
      (shuffle (i + 1), (List.range 10).map (fun k => UInt8.ofNat ((r >>> (3 * k + 7)) % 6)) ++
        [UInt8.ofNat ((r >>> 50) % 16)]))
  let mut bad := 0
  let mut solvable := 0
  for (deal, stacks) in tests do
    let t0 ← IO.monoMsNow
    let expected := leanSolve deal stacks
    if expected.isNone then
      IO.println s!"skip stacks {stacks}: the Lean model reports an error"; continue
    let t1 ← IO.monoMsNow
    match wasmSolve m st deal stacks with
    | .error e => IO.println s!"WASM ERROR {e}"; bad := bad + 1
    | .ok (resp, st') =>
      st := st'
      let t2 ← IO.monoMsNow
      let ok := resp == stacks ++ [expected.getD 255]
      if !ok then bad := bad + 1
      if expected == some 0 then solvable := solvable + 1
      IO.println s!"{if ok then "ok  " else "DIFF"} stacks {stacks}: lean {expected} ({t1-t0} ms), wasm {resp.getLast?} ({t2-t1} ms)"
  IO.println s!"{tests.length} tests, {solvable} solvable, {bad} mismatches"
  return if bad == 0 then 0 else 1
