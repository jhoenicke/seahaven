import Seahaven.Wasm.Func6Miss

/-!
# Func 6 meets its contract

`contract_step`: from the contract at depth bound `m` (for the recursive calls) to the contract
at `m + 1` — the three ways through the entry (`hash == 0`, a memo hit, a memo miss with the
whole search), each wrapped in the frame setup and epilogue by `call_of_block`.
`func6_contract`: the induction on the bound.  It assumes the module facts and `DrainSim6`, the
`busyAces` drain (func 8's drain proof, to be adapted to func 6's locals).
-/

namespace Wasm.Func6Main

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry Func6KS Func6Prologue Func6DrainSpec Func6Miss

theorem runs_append_abrupt {σ} {env : Env σ} : ∀ (l rest : List Instr) (c c' : Cfg σ) (k : Nat),
    Runs env l c (.br k, c') → Runs env (l ++ rest) c (.br k, c') := by
  intro l
  induction l with
  | nil =>
    intro rest c c' k h
    obtain ⟨f, hf⟩ := h
    cases f with
    | zero => simp [execList] at hf
    | succ f => simp [execList] at hf
  | cons i l ih =>
    intro rest c c' k h
    obtain ⟨s1, c1, h1, h2⟩ := runs_cons_inv h
    rcases h2 with ⟨rfl, h2⟩ | ⟨hne, he⟩
    · exact Runs.cons h1 (ih rest c1 c' k h2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Runs.cons_abrupt h1 hne

theorem f6block_eq : f6block = f6entry ++
    (f6miss ++ [.loop .empty f6ksBody] ++ f6mid ++ [f6comp] ++ f6setup ++ [.loop .empty f6pileBody] ++ f6slot) := by
  simp only [f6block, List.append_assoc]

theorem contract_step {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun2 : env.module.funcs[0]? = some SolverCode.func2)
    (hty2 : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (hdrain : DrainSim6) (m : Nat) (hIH : ContractAt env m) : ContractAt env (m + 1) := by
  intro g p v g' st P SP hds hwf hcan hreal hrun hSPg hSP hSPP hP hsz0 hsz hlay htab hhm hpos
  have hst : stackTop = 2164848 := rfl
  have hSP48 : 48 ≤ SP := by omega
  have hbody := Func6Code.func6_body
  by_cases hz : p.hash = 0
  · -- `hash == 0`: the answer is 1
    rw [recCheck_run_hash_zero g p hz] at hrun
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hrun
    refine ⟨st.mem, ?_, rfl, hhm, fun _ _ => rfl⟩
    have R := entry_zero env { st with globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] } P (SP - 48) p hz hpos
      (by simp only; omega) hsz
    have hC := call_of_block env himp hfun6 hty0 st P SP hSPg hSP48 (by omega) st.mem
      (((L0 P (SP - 48)).set 1 (.i32 0#32)).set 9 (.i32 1#32)) (.br 0) 1 (by decide) (Or.inr rfl)
      (by rw [f6block_eq]; exact runs_append_abrupt _ _ _ _ _ R) (by simp [L0]) (by simp [L0])
    simpa using hC
  have hfp : p.freePiles.toNat ≤ 10 := by
    have h := freePiles_bound hcan.toSolverInvMerged
    have : p.freePiles.toInt = (p.freePiles.toNat : Int) := rfl
    omega
  by_cases hfree : slotRead g p.hash = UInt8.ofNat FREESLOT
  · -- a memo miss: the whole search
    have R1 := entry_miss env { st with globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] } P (SP - 48) p g hz hpos hhm
      (by simp only; omega) hsz (by simp only; omega) hfree
    obtain ⟨M', ls', R2, hl2, hl9, hM's, hhm', hM'f⟩ := miss_path_sim env himp hfun2 hty2 hfun6 hty0 hdrain m hIH
      { st with globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] } g g' p v P (SP - 48) hwf hcan hreal (by omega) hz hfree
      hrun rfl (by omega) (by omega) hP (by simp only; omega) hsz hpos hlay htab hhm
    rw [show SP - 48 + 48 = SP by omega] at hM'f
    refine ⟨M', ?_, hM's, hhm', hM'f⟩
    exact call_of_block env himp hfun6 hty0 st P SP hSPg hSP48 (by omega) M' ls' .normal v.toNat v.toNat_lt
      (Or.inl rfl) (by rw [f6block_eq]; exact Runs.append R1 R2) hl2 hl9
  · -- a memo hit: the cached answer
    rw [recCheck_run_cached g p hfp hz hfree] at hrun
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hrun
    obtain ⟨M', ls', R, hM's, hM'f, -, hl2, hl9⟩ := entry_hit env
      { st with globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] } P (SP - 48) p g hz hpos hhm
      (by simp only; omega) hsz (by simp only; omega) hfree
    simp only at hM's hM'f
    refine ⟨M', ?_, hM's, Func6Iter.HashAt.congr6 hhm (fun a h1 h2 => hM'f a (by simp only [hitAddr]; omega)), fun a ha => ?_⟩
    · exact call_of_block env himp hfun6 hty0 st P SP hSPg hSP48 (by omega) M' ls' (.br 0) _ (UInt16.toNat_lt _)
        (Or.inr rfl) (by rw [f6block_eq]; exact runs_append_abrupt _ _ _ _ _ R) hl2 hl9
    · exact hM'f a (by simp only [F6Writable, hashmapAddr, hitAddr, missAddr, BIG_HASH_SIZE] at ha; simp only [hitAddr]; omega)

/-- **Func 6 meets its contract**, given the module facts and the drain (`DrainSim6`). -/
theorem func6_contract {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun2 : env.module.funcs[0]? = some SolverCode.func2)
    (hty2 : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (hdrain : DrainSim6) : Contract env := by
  apply contract_of_at
  intro n
  induction n with
  | zero => intro g p v g' st P SP hds; omega
  | succ m ih => exact contract_step env himp hfun2 hty2 hfun6 hty0 hdrain m ih

end Wasm.Func6Main
