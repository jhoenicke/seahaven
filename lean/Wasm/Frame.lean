import Wasm.Mono

/-!
# Locals a piece of code does not write

`Instr.writes i x`: whether `i` (or any instruction nested in it) is a `local.set x` or
`local.tee x`.  Code that does not write local `x` leaves it alone, whatever happens
inside (calls run in their own frame), and no code changes the number of locals.
-/

namespace Wasm

mutual
/-- `is` contains a `local.set x` or `local.tee x`, at any depth. -/
def writesL : List Instr → Nat → Bool
  | [], _ => false
  | i :: is, x => writesI i x || writesL is x

/-- `i` is, or contains, a `local.set x` or `local.tee x`. -/
def writesI : Instr → Nat → Bool
  | .local_set y, x => y == x
  | .local_tee y, x => y == x
  | .block _ body, x => writesL body x
  | .loop _ body, x => writesL body x
  | .if_ _ thn els, x => writesL thn x || writesL els x
  | _, _ => false
end

variable {σ : Type}

theorem execSimple_locals {i : Instr} {c c' : Cfg σ} (h : execSimple i c = some (.ok c')) (x : Nat)
    (hw : writesI i x = false) :
    c'.locals[x]? = c.locals[x]? ∧ c'.locals.length = c.locals.length := by
  cases i with
  | local_set y =>
    simp only [execSimple] at h
    obtain ⟨⟨v, s⟩, _, h2⟩ := Res.bind_eq_ok.1 (Option.some.inj h)
    split at h2
    · cases h2
      have hyx : y ≠ x := by simpa [writesI] using hw
      exact ⟨List.getElem?_set_ne hyx, List.length_set ..⟩
    · cases h2
  | local_tee y =>
    simp only [execSimple] at h
    obtain ⟨⟨v, s⟩, _, h2⟩ := Res.bind_eq_ok.1 (Option.some.inj h)
    split at h2
    · cases h2
      have hyx : y ≠ x := by simpa [writesI] using hw
      exact ⟨List.getElem?_set_ne hyx, List.length_set ..⟩
    · cases h2
  | block | loop | if_ | br | br_if | br_table | return_ | call => simp [execSimple] at h
  | unreachable => simp [execSimple] at h
  | nop => simp only [execSimple, Option.some.injEq, Res.ok.injEq] at h; subst h; simp
  | local_get | global_get =>
    simp only [execSimple] at h
    obtain ⟨_, _, h2⟩ := Res.bind_eq_ok.1 (Option.some.inj h)
    cases h2; simp
  | global_set y =>
    simp only [execSimple] at h
    obtain ⟨⟨v, s⟩, _, h2⟩ := Res.bind_eq_ok.1 (Option.some.inj h)
    split at h2
    · cases h2; simp
    · cases h2
  | load | store | memory_size | memory_grow | memory_copy | memory_fill =>
    simp only [execSimple] at h
    obtain ⟨_, _, h2⟩ := Res.bind_eq_ok.1 (Option.some.inj h)
    cases h2; simp
  | _ =>
    simp only [execSimple] at h
    obtain ⟨_, _, h2⟩ := Res.bind_eq_ok.1 (Option.some.inj h)
    cases h2; simp

variable (env : Env σ)

theorem frame_all (x : Nat) : ∀ f,
    (∀ is c r, execList env f is c = .ok r → writesL is x = false →
      r.2.locals[x]? = c.locals[x]? ∧ r.2.locals.length = c.locals.length) ∧
    (∀ i c r, execInstr env f i c = .ok r → writesI i x = false →
      r.2.locals[x]? = c.locals[x]? ∧ r.2.locals.length = c.locals.length) := by
  intro f
  induction f with
  | zero => refine ⟨?_, ?_⟩ <;> intros <;> simp_all [execList, execInstr]
  | succ g ih =>
    obtain ⟨ihL, ihI⟩ := ih
    refine ⟨?_, ?_⟩
    · intro is c r h hw
      cases is with
      | nil => simp only [execList, Res.ok.injEq] at h; subst h; simp
      | cons i is =>
        simp only [writesL, Bool.or_eq_false_iff] at hw
        simp only [execList] at h
        obtain ⟨⟨sig, c1⟩, h1, h2⟩ := Res.bind_eq_ok.1 h
        have e1 := ihI _ _ _ h1 hw.1
        cases sig with
        | normal =>
          have e2 := ihL _ _ _ h2 hw.2
          exact ⟨e2.1.trans e1.1, e2.2.trans e1.2⟩
        | br _ => cases h2; exact e1
        | ret => cases h2; exact e1
    · intro i c r h hw
      cases i with
      | block bt body =>
        simp only [execInstr] at h
        obtain ⟨⟨sig, c1⟩, h1, h2⟩ := Res.bind_eq_ok.1 h
        have e1 := ihL _ _ _ h1 (by simpa [writesI] using hw)
        simp only at e1
        split at h2 <;> (cases h2; exact e1)
      | loop bt body =>
        simp only [execInstr] at h
        obtain ⟨⟨sig, c1⟩, h1, h2⟩ := Res.bind_eq_ok.1 h
        have e1 := ihL _ _ _ h1 (by simpa [writesI] using hw)
        simp only at e1
        split at h2
        · cases h2; exact e1
        · have e2 := ihI _ _ _ h2 hw
          exact ⟨e2.1.trans e1.1, e2.2.trans e1.2⟩
        · cases h2; exact e1
        · cases h2; exact e1
      | if_ bt thn els =>
        simp only [execInstr] at h
        obtain ⟨⟨v, s⟩, _, h2⟩ := Res.bind_eq_ok.1 h
        simp only [writesI, Bool.or_eq_false_iff] at hw
        have := ihI _ _ _ h2 (by split <;> simp [writesI, hw.1, hw.2])
        exact this
      | call fi =>
        simp only [execInstr] at h
        obtain ⟨ft, _, h2⟩ := Res.bind_eq_ok.1 h
        obtain ⟨⟨res, st⟩, _, h4⟩ := Res.bind_eq_ok.1 h2
        cases h4; simp
      | br l => simp only [execInstr, Res.pure_eq, Res.ok.injEq] at h; subst h; simp
      | br_if l =>
        simp only [execInstr] at h
        obtain ⟨_, _, h2⟩ := Res.bind_eq_ok.1 h
        cases h2; simp
      | br_table ls d =>
        simp only [execInstr] at h
        obtain ⟨_, _, h2⟩ := Res.bind_eq_ok.1 h
        cases h2; simp
      | return_ => simp only [execInstr, Res.pure_eq, Res.ok.injEq] at h; subst h; simp
      | _ =>
        simp only [execInstr] at h
        split at h
        · rename_i r1 hr1
          obtain ⟨c1, h1, h2⟩ := Res.bind_eq_ok.1 h
          cases h2
          subst h1
          exact execSimple_locals hr1 x hw
        · cases h

/-- Code that does not write local `x` leaves it, and the number of locals, alone. -/
theorem Runs.locals_frame {is c r} (h : Runs env is c r) (x : Nat) (hw : writesL is x = false) :
    r.2.locals[x]? = c.locals[x]? ∧ r.2.locals.length = c.locals.length := by
  obtain ⟨f, hf⟩ := h
  exact (frame_all env x f).1 _ _ _ hf hw

theorem RunsI.locals_frame {i c r} (h : RunsI env i c r) (x : Nat) (hw : writesI i x = false) :
    r.2.locals[x]? = c.locals[x]? ∧ r.2.locals.length = c.locals.length := by
  obtain ⟨f, hf⟩ := h
  exact (frame_all env x f).2 _ _ _ hf hw

end Wasm
