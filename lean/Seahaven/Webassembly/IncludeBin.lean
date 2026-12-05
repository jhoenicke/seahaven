import Lean

/-!
# Reading a binary file at build time

`include_bin% "path"` reads a file (relative to the current source file) while the
file is being elaborated and produces it as a `ByteArray` term.
-/

namespace Wasm.IncludeBin

open Lean Elab Term Meta

syntax (name := includeBin) "include_bin% " str : term

/-- The list literal `[b₀, …]` of `UInt8`s, as an expression. -/
def mkU8List (bs : List UInt8) : Expr :=
  let u8 := Lean.mkConst ``UInt8
  bs.foldr (fun b acc =>
    mkApp3 (Lean.mkConst ``List.cons [0]) u8
      (mkApp3 (Lean.mkConst ``OfNat.ofNat [0]) u8 (mkRawNatLit b.toNat)
        (mkApp (Lean.mkConst ``UInt8.instOfNat) (mkRawNatLit b.toNat))) acc)
    (mkApp (Lean.mkConst ``List.nil [0]) u8)

@[term_elab includeBin] def elabIncludeBin : TermElab := fun stx _ => do
  let some path := stx[1].isStrLit? | throwError "include_bin%: expected a string literal"
  let file ← getFileName
  let dir := (System.FilePath.mk file).parent.getD "."
  let bs ← IO.FS.readBinFile (dir / path)
  return mkApp (Lean.mkConst ``ByteArray.mk) (mkApp2 (Lean.mkConst ``Array.mk [0]) (Lean.mkConst ``UInt8)
    (mkU8List bs.toList))

end Wasm.IncludeBin

namespace Wasm.IncludeBin

open Lean Elab Tactic Meta

/-- Closes `a = b` by `Eq.refl a` without a definitional-equality check in the elaborator:
the kernel checks `a ≡ b` when the declaration is added (as `decide +kernel` does). -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "kernel_rfl: the goal is not an equation"
  g.assign (← mkEqRefl a)
  replaceMainGoal []

end Wasm.IncludeBin
