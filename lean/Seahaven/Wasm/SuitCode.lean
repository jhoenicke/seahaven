import Seahaven.Wasm.SolverCode8

/-!
# The suit loop of function 8, restated

`f8suit` with its 12 unrolled ace checks written as `aceChunk 1 … aceChunk 12`
(`f8suit_eq`, by `rfl`), so that one lemma about `aceChunk v` covers them all.
-/

namespace Wasm.SolverCode8

open Wasm

/-- The check of card value `v` (`1 ≤ v ≤ 12`) of the suit whose base card
`16·suit` is in local 1: if it is not free, leave the scan with it in local 3. -/
def aceChunk (v : Nat) : List Instr :=
  [.local_get 1, .i32_const (UInt32.ofNat (2098688 + v)), .binop .i32 .add,
   .load .i32 .w8 false ⟨0, 0⟩, .local_get 4, .local_get 1,
   .i32_const (UInt32.ofNat (2098624 + v)), .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
   .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .rel .i32 .lt_u,
   .if_ .empty [.local_get 1, .i32_const (UInt32.ofNat v), .binop .i32 .or, .local_set 3, .br 1] []]

/-- After the twelve checks: the king.  If it is not free, leave the scan with it
in local 3; if it is, the whole suit is on the foundation. -/
def kCheck : List Instr :=
  [.local_get 8, .local_tee 3, .load .i32 .w8 false ⟨0, 2098688⟩, .local_get 4, .local_get 3,
   .load .i32 .w8 false ⟨0, 2098624⟩, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩,
   .rel .i32 .lt_u, .br_if 0, .local_get 5, .local_get 13, .binop .i32 .add, .local_get 7,
   .i32_const 1, .binop .i32 .sub, .local_tee 1, .store .i32 .w8 ⟨0, 0⟩, .local_get 2,
   .local_get 2, .load .i32 .w8 false ⟨0, 44⟩, .local_get 1, .i32_const 15, .binop .i32 .and,
   .binop .i32 .sub, .store .i32 .w8 ⟨0, 44⟩, .br 1]

/-- The king-frontier walk. -/
def kingLoop : List Instr :=
  [.local_get 8, .local_tee 3, .i32_const 1, .binop .i32 .sub, .local_set 8, .local_get 3,
   .i32_const 2098688, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .local_get 4, .local_get 3,
   .i32_const 2098624, .binop .i32 .add, .load .i32 .w8 false ⟨0, 0⟩, .binop .i32 .add,
   .load .i32 .w8 false ⟨0, 0⟩, .rel .i32 .ge_u, .br_if 0]

/-- A non-free card was found: store the ace, then walk down from the king. -/
def foundPath : List Instr :=
  [.local_get 5, .local_get 13, .binop .i32 .add, .local_get 3, .i32_const 1, .binop .i32 .sub,
   .local_tee 1, .store .i32 .w8 ⟨0, 0⟩, .local_get 2, .local_get 2, .load .i32 .w8 false ⟨0, 44⟩,
   .local_get 1, .i32_const 15, .binop .i32 .and, .binop .i32 .sub, .store .i32 .w8 ⟨0, 44⟩,
   .loop .empty kingLoop]

def suitHead : List Instr :=
  [.local_get 5, .i32_const 4, .binop .i32 .shl, .local_tee 1, .i32_const 13, .binop .i32 .or,
   .local_set 8]

def suitTail : List Instr :=
  [.local_get 5, .local_get 15, .binop .i32 .add, .local_get 3, .store .i32 .w8 ⟨0, 0⟩,
   .local_get 7, .i32_const 16, .binop .i32 .add, .local_set 7, .local_get 5, .i32_const 1,
   .binop .i32 .add, .local_tee 5, .i32_const 4, .rel .i32 .ne, .br_if 0]

set_option maxRecDepth 100000 in
theorem f8suit_eq : f8suit =
    suitHead ++ [.block .empty ([.block .empty ((List.range' 1 12).flatMap aceChunk ++ kCheck)] ++
      foundPath)] ++ suitTail := rfl

/-! ## The cleanup calls -/

/-- `forcedKings &= SolverCleanupPile(i, &game)` (local 1 holds `&game`). -/
def callChunk (i : Nat) : List Instr :=
  [.i32_const (UInt32.ofNat i), .local_get 1, .call 2, .binop .i32 .and]

def midHead : List Instr :=
  [.i32_const 0, .local_get 2, .i32_const 12, .binop .i32 .add, .local_tee 1, .call 2]

def midTail : List Instr :=
  [.local_set 16, .local_get 2, .load .i32 .w32 false ⟨2, 12⟩, .local_set 6, .local_get 2,
   .load .i32 .w8 false ⟨0, 46⟩, .local_tee 3]

theorem f8mid_eq : f8mid = midHead ++ (List.range' 1 9).flatMap callChunk ++ midTail := rfl

end Wasm.SolverCode8
