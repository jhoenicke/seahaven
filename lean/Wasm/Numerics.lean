import Wasm.Syntax

/-!
# WebAssembly integer numerics

The integer operators of spec section 4.3.2, generic in the bit width `n`
(32 or 64) and stated on `BitVec n`.  `none` means the operator traps
(division by zero, signed division overflow).
-/

namespace Wasm.Num

variable {n : Nat}

def clz (a : BitVec n) : Nat :=
  if a.toNat = 0 then n else n - (Nat.log2 a.toNat + 1)

def ctz (a : BitVec n) : Nat :=
  go n a.toNat 0
where
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, x, acc => if x % 2 = 1 then acc else go k (x / 2) (acc + 1)

def popcnt (a : BitVec n) : Nat :=
  go n a.toNat 0
where
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, x, acc => go k (x / 2) (acc + x % 2)

def unop : IUnOp → BitVec n → BitVec n
  | .clz, a => BitVec.ofNat n (clz a)
  | .ctz, a => BitVec.ofNat n (ctz a)
  | .popcnt, a => BitVec.ofNat n (popcnt a)

def binop : IBinOp → BitVec n → BitVec n → Option (BitVec n)
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div_u, a, b => if b = 0 then none else some (a / b)
  | .div_s, a, b =>
    if b = 0 then none
    else if a = BitVec.intMin n ∧ b = BitVec.allOnes n then none
    else some (a.sdiv b)
  | .rem_u, a, b => if b = 0 then none else some (a % b)
  | .rem_s, a, b => if b = 0 then none else some (a.srem b)
  | .and, a, b => some (a &&& b)
  | .or, a, b => some (a ||| b)
  | .xor, a, b => some (a ^^^ b)
  | .shl, a, b => some (a <<< (b.toNat % n))
  | .shr_u, a, b => some (a >>> (b.toNat % n))
  | .shr_s, a, b => some (a.sshiftRight (b.toNat % n))
  | .rotl, a, b => some (a.rotateLeft (b.toNat % n))
  | .rotr, a, b => some (a.rotateRight (b.toNat % n))

def relop : IRelOp → BitVec n → BitVec n → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt_s, a, b => a.slt b
  | .lt_u, a, b => a.ult b
  | .gt_s, a, b => b.slt a
  | .gt_u, a, b => b.ult a
  | .le_s, a, b => a.sle b
  | .le_u, a, b => a.ule b
  | .ge_s, a, b => b.sle a
  | .ge_u, a, b => b.ule a

/-- Sign-extend the low `bits` bits of `a` to the full width. -/
def extendS (bits : Nat) (a : BitVec n) : BitVec n :=
  (a.setWidth bits).signExtend n

end Wasm.Num
