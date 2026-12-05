import Wasm.Exec

/-!
# Fuel monotonicity and the `Runs` relations

Not part of the trusted specification: tools for proving things about
`Exec.lean`.

More fuel never changes an `ok` result (`execList_mono` etc.).  This lets
proofs forget the fuel entirely: `Runs env is c r` says the instruction
sequence `is` started in `c` terminates with `r` for some (hence all larger)
fuel, and the lemmas below compose such facts structurally.
-/

namespace Wasm

variable {σ : Type} {α β : Type}

@[simp] theorem Res.ok_bind (a : α) (f : α → Res β) : (Res.ok a >>= f) = f a := rfl
@[simp] theorem Res.trap_bind (m : String) (f : α → Res β) : (Res.trap m >>= f) = .trap m := rfl
@[simp] theorem Res.fuel_bind (f : α → Res β) : (Res.fuel >>= f) = .fuel := rfl
@[simp] theorem Res.pure_eq (a : α) : (pure a : Res α) = .ok a := rfl

theorem Res.bind_eq_ok {x : Res α} {f : α → Res β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp

@[simp] theorem Res.ofOption_some (a : α) (m : String) : Res.ofOption (some a) m = .ok a := rfl
@[simp] theorem Res.ofOption_none (m : String) : Res.ofOption (none : Option α) m = .trap m := rfl

section Mono

variable (env : Env σ)

theorem mono_all : ∀ f,
    (∀ is c r, execList env f is c = .ok r → ∀ f', f ≤ f' → execList env f' is c = .ok r) ∧
    (∀ i c r, execInstr env f i c = .ok r → ∀ f', f ≤ f' → execInstr env f' i c = .ok r) ∧
    (∀ fi args st r, invoke env f fi args st = .ok r →
      ∀ f', f ≤ f' → invoke env f' fi args st = .ok r) := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [execList, execInstr, invoke]
  | succ g ih =>
    obtain ⟨ihL, ihI, ihV⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro is c r h f' hf
      obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
      have hg : g ≤ g' := by omega
      cases is with
      | nil => simpa [execList] using h
      | cons i is =>
        simp only [execList] at h ⊢
        obtain ⟨⟨sig, c1⟩, h1, h2⟩ := Res.bind_eq_ok.1 h
        rw [ihI _ _ _ h1 _ hg]
        simp only [Res.ok_bind] at h2 ⊢
        cases sig with
        | normal => exact ihL _ _ _ h2 _ hg
        | br _ => exact h2
        | ret => exact h2
    · intro i c r h f' hf
      obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
      have hg : g ≤ g' := by omega
      cases i with
      | block bt body =>
        simp only [execInstr] at h ⊢
        obtain ⟨⟨sig, c1⟩, h1, h2⟩ := Res.bind_eq_ok.1 h
        rw [ihL _ _ _ h1 _ hg]
        exact h2
      | loop bt body =>
        simp only [execInstr] at h ⊢
        obtain ⟨⟨sig, c1⟩, h1, h2⟩ := Res.bind_eq_ok.1 h
        rw [ihL _ _ _ h1 _ hg]
        simp only [Res.ok_bind] at h2 ⊢
        split at h2
        · exact h2
        · exact ihI _ _ _ h2 _ hg
        · exact h2
        · exact h2
      | if_ bt thn els =>
        simp only [execInstr] at h ⊢
        obtain ⟨⟨v, s⟩, h1, h2⟩ := Res.bind_eq_ok.1 h
        rw [h1]
        exact ihI _ _ _ h2 _ hg
      | call fi =>
        simp only [execInstr] at h ⊢
        obtain ⟨ft, h1, h2⟩ := Res.bind_eq_ok.1 h
        rw [h1]
        simp only [Res.ok_bind] at h2 ⊢
        obtain ⟨⟨res, st⟩, h3, h4⟩ := Res.bind_eq_ok.1 h2
        rw [ihV _ _ _ _ h3 _ hg]
        exact h4
      | _ => simpa only [execInstr] using h
    · intro fi args st r h f' hf
      obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
      have hg : g ≤ g' := by omega
      simp only [invoke] at h ⊢
      split
      · simpa [*] using h
      · rename_i hfi
        simp only [hfi, if_false] at h
        obtain ⟨func, h1, h2⟩ := Res.bind_eq_ok.1 h
        rw [h1]
        simp only [Res.ok_bind] at h2 ⊢
        obtain ⟨ft, h3, h4⟩ := Res.bind_eq_ok.1 h2
        rw [h3]
        simp only [Res.ok_bind] at h4 ⊢
        obtain ⟨⟨sig, c⟩, h5, h6⟩ := Res.bind_eq_ok.1 h4
        rw [ihL _ _ _ h5 _ hg]
        exact h6

theorem execList_mono {f f' is c r} (h : execList env f is c = .ok r) (hf : f ≤ f') :
    execList env f' is c = .ok r := (mono_all env f).1 is c r h f' hf

theorem execInstr_mono {f f' i c r} (h : execInstr env f i c = .ok r) (hf : f ≤ f') :
    execInstr env f' i c = .ok r := (mono_all env f).2.1 i c r h f' hf

theorem invoke_mono {f f' fi args st r} (h : invoke env f fi args st = .ok r) (hf : f ≤ f') :
    invoke env f' fi args st = .ok r := (mono_all env f).2.2 fi args st r h f' hf

end Mono

/-! ## Fuel-free judgements -/

/-- `is` run from `c` terminates with signal and configuration `r`. -/
def Runs (env : Env σ) (is : List Instr) (c : Cfg σ) (r : Signal × Cfg σ) : Prop :=
  ∃ f, execList env f is c = .ok r

/-- Instruction `i` run from `c` terminates with `r`. -/
def RunsI (env : Env σ) (i : Instr) (c : Cfg σ) (r : Signal × Cfg σ) : Prop :=
  ∃ f, execInstr env f i c = .ok r

/-- Calling `fi` with `args` terminates with results and store `r`. -/
def Calls (env : Env σ) (fi : Nat) (args : List Val) (st : Store σ) (r : List Val × Store σ) :
    Prop :=
  ∃ f, invoke env f fi args st = .ok r

variable {env : Env σ}

theorem RunsI.of_eq {i c r r'} (h : RunsI env i c r) (e : r = r') : RunsI env i c r' := e ▸ h
theorem Runs.of_eq {is c r r'} (h : Runs env is c r) (e : r = r') : Runs env is c r' := e ▸ h

theorem Runs.nil (c : Cfg σ) : Runs env [] c (.normal, c) := ⟨1, rfl⟩

theorem Runs.cons {i is c c1 r} (h1 : RunsI env i c (.normal, c1)) (h2 : Runs env is c1 r) :
    Runs env (i :: is) c r := by
  obtain ⟨f1, h1⟩ := h1
  obtain ⟨f2, h2⟩ := h2
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [execList]
  rw [execInstr_mono env h1 (Nat.le_max_left _ _)]
  exact execList_mono env h2 (Nat.le_max_right _ _)

/-- A branch or return leaves the rest of the sequence unexecuted. -/
theorem Runs.cons_abrupt {i is c c1 sig} (h1 : RunsI env i c (sig, c1)) (hs : sig ≠ .normal) :
    Runs env (i :: is) c (sig, c1) := by
  obtain ⟨f1, h1⟩ := h1
  refine ⟨f1 + 1, ?_⟩
  simp only [execList, h1, Res.ok_bind]
  cases sig with
  | normal => exact absurd rfl hs
  | br _ => rfl
  | ret => rfl

/-- A non-control instruction is one `execSimple` step. -/
theorem RunsI.simple {i c c1} (h : execSimple i c = some (.ok c1)) :
    RunsI env i c (.normal, c1) := by
  refine ⟨1, ?_⟩
  cases i <;> simp_all [execInstr, execSimple]

/-- The workhorse for straight-line code: step a non-control instruction.
Stated with a `match` so that `simp` can compute the next configuration. -/
theorem Runs.step {i is c r}
    (h : match execSimple i c with
      | some (.ok c1) => Runs env is c1 r
      | _ => False) :
    Runs env (i :: is) c r := by
  split at h
  · exact Runs.cons (RunsI.simple (by assumption)) h
  · exact h.elim

theorem Runs.append {is₁ is₂ c c1 r} (h1 : Runs env is₁ c (.normal, c1))
    (h2 : Runs env is₂ c1 r) : Runs env (is₁ ++ is₂) c r := by
  induction is₁ generalizing c with
  | nil =>
    obtain ⟨f, hf⟩ := h1
    cases f with
    | zero => simp [execList] at hf
    | succ f => simp [execList] at hf; subst hf; simpa using h2
  | cons i is ih =>
    obtain ⟨f, hf⟩ := h1
    cases f with
    | zero => simp [execList] at hf
    | succ f =>
      simp only [execList] at hf
      obtain ⟨⟨sig, c2⟩, h3, h4⟩ := Res.bind_eq_ok.1 hf
      cases sig with
      | normal => exact Runs.cons ⟨f, h3⟩ (ih ⟨f, h4⟩)
      | br _ => simp at h4
      | ret => simp at h4

/-! ## Structured control -/

theorem RunsI.block {bt body c c1 sig np nr}
    (har : env.module.blockArity bt = (np, nr))
    (h : Runs env body { c with stack := c.stack.take np } (sig, c1)) :
    RunsI env (.block bt body) c
      (match sig with
       | .normal => (.normal, { c1 with stack := c1.stack ++ c.stack.drop np })
       | .br 0 => (.normal, { c1 with stack := c1.stack.take nr ++ c.stack.drop np })
       | .br (k + 1) => (.br k, { c1 with stack := c1.stack ++ c.stack.drop np })
       | .ret => (.ret, { c1 with stack := c1.stack ++ c.stack.drop np })) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f + 1, ?_⟩
  simp only [execInstr, har, hf, Res.ok_bind]
  rcases sig with _ | (_ | _) | _ <;> rfl

/-- A loop whose body falls through. -/
theorem RunsI.loop_exit {bt body c c1 np nr}
    (har : env.module.blockArity bt = (np, nr))
    (h : Runs env body { c with stack := c.stack.take np } (.normal, c1)) :
    RunsI env (.loop bt body) c (.normal, { c1 with stack := c1.stack ++ c.stack.drop np }) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f + 1, by simp only [execInstr, har, hf, Res.ok_bind]; rfl⟩

/-- A loop whose body branches back: the loop runs again. -/
theorem RunsI.loop_again {bt body c c1 np nr r}
    (har : env.module.blockArity bt = (np, nr))
    (h : Runs env body { c with stack := c.stack.take np } (.br 0, c1))
    (hr : RunsI env (.loop bt body) { c1 with stack := c1.stack.take np ++ c.stack.drop np } r) :
    RunsI env (.loop bt body) c r := by
  obtain ⟨f1, h1⟩ := h
  obtain ⟨f2, h2⟩ := hr
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [execInstr, har, execList_mono env h1 (Nat.le_max_left _ _), Res.ok_bind]
  exact execInstr_mono env h2 (Nat.le_max_right _ _)

/-- A loop whose body branches out past the loop's own label. -/
theorem RunsI.loop_out {bt body c c1 np nr k}
    (har : env.module.blockArity bt = (np, nr))
    (h : Runs env body { c with stack := c.stack.take np } (.br (k + 1), c1)) :
    RunsI env (.loop bt body) c (.br k, { c1 with stack := c1.stack ++ c.stack.drop np }) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f + 1, by simp only [execInstr, har, hf, Res.ok_bind]; rfl⟩

theorem RunsI.if_ {bt thn els c v s r}
    (hs : c.stack = .i32 v :: s)
    (h : RunsI env (.block bt (if v ≠ 0 then thn else els)) { c with stack := s } r) :
    RunsI env (.if_ bt thn els) c r := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f + 1, by simp only [execInstr, hs, popI32, Res.ok_bind]; exact hf⟩

theorem RunsI.br (l : Nat) (c : Cfg σ) : RunsI env (.br l) c (.br l, c) := ⟨1, rfl⟩

theorem RunsI.br_if {l c v s} (hs : c.stack = .i32 v :: s) :
    RunsI env (.br_if l) c (if v ≠ 0 then .br l else .normal, { c with stack := s }) :=
  ⟨1, by simp only [execInstr, hs, popI32, Res.ok_bind]; rfl⟩

theorem RunsI.return_ (c : Cfg σ) : RunsI env .return_ c (.ret, c) := ⟨1, rfl⟩

/-- A `call` instruction, given what the callee does. -/
theorem RunsI.call {fi c ft res st'} (hft : env.module.funcType? fi = some ft)
    (h : Calls env fi ((c.stack.take ft.params.length).reverse) c.store (res, st')) :
    RunsI env (.call fi) c
      (.normal, { c with store := st', stack := res.reverse ++ c.stack.drop ft.params.length }) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f + 1, by simp only [execInstr, hft, Res.ofOption_some, Res.ok_bind, hf]; rfl⟩

/-- Calling a function of the module (not an import). -/
theorem Calls.func {fi args st func ft sig c}
    (himp : env.module.imports.length ≤ fi)
    (hf : env.module.funcs[fi - env.module.imports.length]? = some func)
    (ht : env.module.types[func.typeIdx]? = some ft)
    (h : Runs env func.body
      { store := st, locals := args ++ func.locals.map ValType.default, stack := [] } (sig, c)) :
    Calls env fi args st ((c.stack.take ft.results.length).reverse, c.store) := by
  obtain ⟨f, h⟩ := h
  refine ⟨f + 1, ?_⟩
  simp only [invoke, show ¬ fi < env.module.imports.length by omega, if_false, hf, ht,
    Res.ofOption_some, Res.ok_bind, h]; rfl

end Wasm
