import Wasm.Decode
import Wasm.Encode
import Seahaven.Webassembly.Code
import Seahaven.Webassembly.Glue
import Seahaven.Solver
open Wasm Seahaven.Webassembly

/-! Builds the hand-written solver module, writes it to the path given as the first
argument, checks that the trusted decoder reads it back unchanged, and compares it with
`Solver.initcard`/`Solver.solve` on random deals and positions. -/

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

def call1 (m : Module) (func : String) (data : List UInt8) (st : Store Unit) :
    Except String (Option Nat × Store Unit) :=
  match Glue.message m (10^15) func data st with
  | .ok (some [.i32 r], st) => .ok (some r.toNat, st)
  | .ok (none, st) => .ok (none, st)
  | .ok (some _, _) => .error s!"{func}: unexpected results"
  | .trap msg => .error s!"{func} trapped: {msg}"
  | .fuel => .error s!"{func} out of fuel"

def main (args : List String) : IO UInt32 := do
  let out := args.headD "solver.wasm"
  let n := (args.getD 1 "20").toNat!
  let m := Code.solverModule
  let bytes := encodeModule m
  IO.FS.writeBinFile out bytes
  IO.println s!"wrote {out}: {bytes.size} bytes, {m.funcs.length} functions"
  match decodeModule bytes with
  | .error e => IO.println s!"DECODE ERROR {e}"; return 1
  | .ok m' => if m' == m then IO.println "decoder round trip: ok"
              else IO.println "DECODER ROUND TRIP DIFFERS"; return 1
  let mut st ← match instantiate m () with
    | .error e => throw (IO.userError e)
    | .ok st => pure st
  -- rejected and malformed messages
  match call1 m "solve" (List.replicate 65 0) st with
  | .ok (none, _) => IO.println "65-byte message rejected: ok"
  | _ => IO.println "65-byte message NOT rejected"; return 1
  match call1 m "solve" [1, 2, 3] st with
  | .ok (some 255, _) => IO.println "short solve query answered 255: ok"
  | _ => IO.println "short solve query: WRONG"; return 1
  let sample : List UInt8 := [8,14,20,48,51,36,52,18,30,19,24,3,10,22,1,31,26,28,45,9,15,35,7,46,40,33,38,23,4,29,5,17,44,37,11,43,50,13,47,34,6,12,2,32,41,49,39,25,16,27,42,21]
  let tests : List (List UInt8 × List UInt8) :=
    ([(sample, [1,5,1,4,0,0,0,5,5,4,14]), (sample, [5,5,5,5,5,5,5,5,5,5,0])] : List (List UInt8 × List UInt8)) ++
    ((List.range n).map fun i => (shuffle (i + 1), ([5,5,5,5,5,5,5,5,5,5,0] : List UInt8))) ++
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
    let res := do
      let (_, st1) ← call1 m "initcard" deal st
      let (r, st2) ← call1 m "solve" stacks st1
      pure (r, st2)
    match res with
    | .error e => IO.println s!"WASM ERROR {e}"; bad := bad + 1
    | .ok (r, st') =>
      st := st'
      let t2 ← IO.monoMsNow
      let ok := r == (expected.map (·.toNat))
      if !ok then bad := bad + 1
      if expected == some 0 then solvable := solvable + 1
      IO.println s!"{if ok then "ok  " else "DIFF"} stacks {stacks}: lean {expected} ({t1-t0} ms), wasm {r} ({t2-t1} ms)"
  IO.println s!"{tests.length} tests, {solvable} solvable, {bad} mismatches"
  return if bad == 0 then 0 else 1
