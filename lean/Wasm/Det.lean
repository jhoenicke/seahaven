import Wasm.Mono

/-!
# Determinism of terminating runs

`Runs`, `RunsI` and `Calls` say "with *some* fuel the interpreter returns `r`".  The
interpreter is a function and more fuel never changes a result (`execList_mono`), so two
terminating runs from the same configuration agree.  This is what turns the forward
simulation lemmas ("whenever Lean returns `v`, the wasm run that returns `v` exists")
into the statement "every terminating wasm run returns `v`".
-/

namespace Wasm

variable {σ : Type} (env : Env σ)

theorem Runs.det {is c r₁ r₂} (h₁ : Runs env is c r₁) (h₂ : Runs env is c r₂) : r₁ = r₂ := by
  obtain ⟨f₁, h₁⟩ := h₁
  obtain ⟨f₂, h₂⟩ := h₂
  have e₁ := execList_mono env h₁ (Nat.le_max_left f₁ f₂)
  have e₂ := execList_mono env h₂ (Nat.le_max_right f₁ f₂)
  rw [e₁] at e₂
  exact Res.ok.inj e₂

theorem RunsI.det {i c r₁ r₂} (h₁ : RunsI env i c r₁) (h₂ : RunsI env i c r₂) : r₁ = r₂ := by
  obtain ⟨f₁, h₁⟩ := h₁
  obtain ⟨f₂, h₂⟩ := h₂
  have e₁ := execInstr_mono env h₁ (Nat.le_max_left f₁ f₂)
  have e₂ := execInstr_mono env h₂ (Nat.le_max_right f₁ f₂)
  rw [e₁] at e₂
  exact Res.ok.inj e₂

theorem Calls.det {fi args st r₁ r₂} (h₁ : Calls env fi args st r₁) (h₂ : Calls env fi args st r₂) :
    r₁ = r₂ := by
  obtain ⟨f₁, h₁⟩ := h₁
  obtain ⟨f₂, h₂⟩ := h₂
  have e₁ := invoke_mono env h₁ (Nat.le_max_left f₁ f₂)
  have e₂ := invoke_mono env h₂ (Nat.le_max_right f₁ f₂)
  rw [e₁] at e₂
  exact Res.ok.inj e₂

/-- Any fuel that makes the interpreter return a result returns the one a `Calls` names. -/
theorem Calls.invoke_eq {fi args st r f r'} (h : Calls env fi args st r)
    (h' : invoke env f fi args st = .ok r') : r' = r :=
  Calls.det env ⟨f, h'⟩ h

end Wasm
