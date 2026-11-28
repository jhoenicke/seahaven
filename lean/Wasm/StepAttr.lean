import Lean.Meta.Tactic.Simp.RegisterCommand

/-! The simp set used by the `wstep` tactic (see `Wasm/Step.lean`).  It has
to be registered in its own file before it can be used. -/

register_simp_attr wasm_step
