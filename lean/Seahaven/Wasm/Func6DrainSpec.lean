import Seahaven.Wasm.Func6Move
import Seahaven.Wasm.Func6DrainCode

/-!
# Func 6: the drain statement, and the contract at a fixed depth

* `ContractAt env n`: `Func6Contract.Contract` for one `n` (the induction runs on `n`, the
  recursive call uses `n - 1`); `contract_of_at` puts them back together.
* `DrainSim6`: what func 6's `busyAces` drain does, stated as func 8's `drain_sim` is, against
  the same Lean `drainBody` loop.  The rest of func 6 is proved assuming it; the proof,
  func 8's adapted to func 6's locals, is `Func6Drain.drain_sim6` (`Func6DrainLoop`).
-/

namespace Wasm.Func6DrainSpec

open Wasm SolverLayout Solver SolverSpec Func6Contract Func6PileCode Func6DrainCode

/-- The contract of func 6 for one bound `n` on the depth sum. -/
def ContractAt {σ} (env : Env σ) (n : Nat) : Prop :=
  ∀ (g : Globals) (p : PosType) (v : UInt16) (g' : Globals) (st : Store σ) (P SP : Nat),
    DepthSum p < n → WellFormedLayout g → IsCanonicalPos g p →
    (∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g.pos2card[q]'hq)[dd]'hd).toNat < 64) →
    EStateM.run (recCheckSolvable p) g = .ok v g' →
    st.globals = #[.i32 (BitVec.ofNat 32 SP)] →
    2099400 + 48 * n ≤ SP → SP ≤ P → P + 36 ≤ stackTop →
    stackTop ≤ st.mem.size → st.mem.size < 2 ^ 32 →
    LayoutAt st.mem g → TablesAt st.mem → HashAt st.mem g.hashmap → PosAt st.mem P p →
    ∃ mem' : ByteArray,
      Calls env 6 [.i32 (BitVec.ofNat 32 P)] st ([.i32 (BitVec.ofNat 32 v.toNat)], { st with mem := mem' }) ∧
      mem'.size = st.mem.size ∧ HashAt mem' g'.hashmap ∧
      ∀ a, ¬ F6Writable SP n a → mem'.get! a = st.mem.get! a

theorem contract_of_at {σ} (env : Env σ) (h : ∀ n, ContractAt env n) : Contract env :=
  fun n g p v g' st P SP => h n g p v g' st P SP

/-- **Func 6's drain** (func 8's `DrainLoop.drain_sim` for func 6; proved as
`Func6Drain.drain_sim6`): the child struct at `F` runs the Lean `drainBody` loop;
`forcedKings` accumulates in local 21. -/
def DrainSim6 : Prop :=
  ∀ {σ : Type} (env : Env σ) (st : Store σ) (g : Globals) (F : Nat) (game : PosType) (acc : UInt16)
    (M : ByteArray) (ls : List Val) (accF : UInt16) (sF : Globals × PosType),
    WellFormedLayout g → 2099400 ≤ F → st.mem.size < 2 ^ 32 →
    (∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10) →
    (∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64) →
    SolverInvMerged g game →
    M.size = st.mem.size → F + 48 ≤ M.size → LayoutAt M g → TablesAt M → PosAt M F game →
    ls.length = 35 → ls[1]? = some (.i32 (BitVec.ofNat 32 game.busyAces.toNat)) →
    ls[2]? = some (.i32 (BitVec.ofNat 32 F)) →
    ls[17]? = some (.i32 (BitVec.ofNat 32 (F + 4))) →
    ls[20]? = some (.i32 (BitVec.ofNat 32 (F + 14))) →
    ls[21]? = some (.i32 (BitVec.ofNat 32 acc.toNat)) →
    ls[28]? = some (.i32 (BitVec.ofNat 32 (F + 28))) →
    ls[29]? = some (.i32 (BitVec.ofNat 32 (F + 24))) →
    Lean.Loop.forIn Lean.Loop.mk acc drainBody (g, game) = .ok accF sF →
    ∃ (M' : ByteArray) (ls' : List Val),
      Runs env [.if_ .empty pDrainBody []]
        ⟨{ st with mem := M }, ls, [.i32 (BitVec.ofNat 32 game.busyAces.toNat)]⟩
        (.normal, ⟨{ st with mem := M' }, ls', []⟩) ∧
      ls'[21]? = some (.i32 (BitVec.ofNat 32 accF.toNat)) ∧
      sF.1 = g ∧ SolverInvMerged g sF.2 ∧ M'.size = M.size ∧
      (∀ a, a < F ∨ F + 36 ≤ a → M'.get! a = M.get! a) ∧ PosAt M' F sF.2

end Wasm.Func6DrainSpec
