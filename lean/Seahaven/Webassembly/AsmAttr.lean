import Lean

/-! The simp set `asm` unfolds the assembler vocabulary (`Asm`), the local-variable names of
the solver functions and the addresses of `Layout` into plain instructions and numerals. -/

register_simp_attr asm
