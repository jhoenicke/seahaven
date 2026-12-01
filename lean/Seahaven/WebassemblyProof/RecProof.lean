import Seahaven.WebassemblyProof.RecLean

/-!
# `recCheck` refines `Solver.recCheckSolvable`

`RecContract env n`: for positions with `DepthSum < n`, calling `recCheck` on the slot at `P`
returns Lean's value, leaves the memo table holding Lean's new table, and writes nothing but the
memo table and `[P + 36, P + 48 n)` (this level's `possibleKings` and the children's slots).
Proved by induction on `n`.
-/

namespace Seahaven.WebassemblyProof.RecProof

open Wasm Solver SolverSpec Seahaven.Webassembly Layout Code Asm CleanupPileSim MoveAcesSim
  DrainSim SlotProof RecLean

/-- What `recCheck` at `P` may write: the memo table and `[P + 36, P + 48 n)`. -/
def RWrite (P n : Nat) (M M' : ByteArray) : Prop :=
  M'.size = M.size ∧ ∀ a, ¬ (1472 ≤ a ∧ a < 1472 + 2 * BIG_HASH_SIZE) → ¬ (P + 36 ≤ a ∧ a < P + 48 * n) →
    M'.get! a = M.get! a

def RecContract {σ} (env : Env σ) (n : Nat) : Prop :=
  ∀ (g : Globals) (p : PosType) (v : UInt16) (g' : Globals) (st : Store σ) (P : Nat),
    DepthSum p < n → WellFormedLayout g → IsCanonicalPos g p →
    EStateM.run (recCheckSolvable p) g = .ok v g' →
    arenaAddr ≤ P → P + 48 * n ≤ arenaEnd →
    LayoutAt st.mem g → TablesAt st.mem → HashAt st.mem g.hashmap → PosAt st.mem P p →
    ∃ mem', Calls env fRecCheck [.i32 (BitVec.ofNat 32 P)] st
        ([.i32 (BitVec.ofNat 32 v.toNat)], { st with mem := mem' }) ∧
      HashAt mem' g'.hashmap ∧ RWrite P n st.mem mem'

/-- The locals of `recCheck`. -/
def rl (P H ci sh allk comp sol pile : Nat) (x8 x9 x10 x11 : Val) (child : Nat) (x13 x14 x15 : Val)
    (cached : Nat) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 ci),
   .i32 (BitVec.ofNat 32 sh), .i32 (BitVec.ofNat 32 allk), .i32 (BitVec.ofNat 32 comp),
   .i32 (BitVec.ofNat 32 sol), .i32 (BitVec.ofNat 32 pile), x8, x9, x10, x11,
   .i32 (BitVec.ofNat 32 child), x13, x14, x15, .i32 (BitVec.ofNat 32 cached)]

def z : Val := .i32 (BitVec.ofNat 32 0)

theorem recCheck_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fRecCheck - env.module.imports.length]? = some Code.recCheck.toFunc := by
  rw [hmod]; rfl

theorem recCheck_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.recCheck.toFunc.typeIdx]? = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem recCheck_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fRecCheck = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem recCheck_locals : Code.recCheck.toFunc.locals.map ValType.default =
    [z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z] := rfl

theorem recCheck_body :
    Code.recCheck.toFunc.body = rcEntry ++ (rcPre ++ (.block .empty [.loop .empty rcLoop] :: rcPost)) := by
  simp only [FnDef.toFunc, Code.recCheck, asm, List.append_assoc, List.cons_append, List.nil_append]

/-- `hash == 0`: the answer is 1. -/
theorem entry_zero {σ} (env : Env σ) (st : Store σ) (P : Nat) (p : PosType)
    (hs : st.mem.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hpos : PosAt st.mem P p) (hz : p.hash = 0) :
    Runs env rcEntry ⟨st, [.i32 (BitVec.ofNat 32 P), z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z], []⟩
      (.ret, ⟨st, rl P 0 0 0 0 0 0 0 z z z z 0 z z z 0, [.i32 (BitVec.ofNat 32 1)]⟩) := by
  have hh : readLE st.mem P 4 = 0 := by rw [show readLE st.mem P 4 = p.hash.toNat from hpos.hash, hz]; rfl
  simp only [rcEntry, rl, z, asm]
  iterate 4 hstep [hh]
  refine MoveSim.ret_then (v := 1#32) (by decide) ?_
  hstep
  exact Runs.cons_abrupt (RunsI.return_ _) (by simp)

/-- The entry for a non-zero hash, up to the memo test: `cached` is `slotRead`. -/
theorem entry_pre {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ) (P : Nat)
    (p : PosType) (g : Globals) (hs : st.mem.size = 2162688) (hP : 2098816 ≤ P)
    (hPs : P + 36 ≤ 2162688) (hpos : PosAt st.mem P p) (htab : TablesAt st.mem)
    (hm : HashAt st.mem g.hashmap) (hz : p.hash ≠ 0) (hfp : p.freePiles.toNat ≤ 10)
    (rest : List Instr) (r)
    (h : Runs env (.if_ .empty [.local_get 16, .return_] [] :: rest)
      ⟨st, rl P p.hash.toNat (p.freePiles.toNat * 3) (closureInfoOf p).shiftValue.toNat 0 0 0 0
        z z z z 0 z z z (slotRead g p.hash).toNat,
        [.i32 (if (slotRead g p.hash).toNat ≠ 255 then 1 else 0)]⟩ r) :
    Runs env (rcEntry ++ rest)
      ⟨st, [.i32 (BitVec.ofNat 32 P), z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z], []⟩ r := by
  have hh : readLE st.mem P 4 = p.hash.toNat := hpos.hash
  have hH := p.hash.toNat_lt
  have hHz : p.hash.toNat ≠ 0 := fun h0 => hz (UInt32.toNat_inj.1 (by rw [h0]; rfl))
  have hfpm : st.mem.get! (P + 33) = p.freePiles := hpos.get_freePiles
  have hci := (htab.closureInfos p.freePiles.toNat (by omega)).1
  simp only [u8, readLE_one, closureInfosAddr] at hci
  have hco : closureInfoOf p = closureInfos[p.freePiles.toNat]'(by omega) := by
    simp only [closureInfoOf, Nat.min_eq_left hfp]; rfl
  have hsh : st.mem.get! (p.freePiles.toNat * 3 + 1040) = (closureInfoOf p).shiftValue := by
    rw [show p.freePiles.toNat * 3 + 1040 = 1040 + 3 * p.freePiles.toNat by omega, hco]
    exact UInt8.toNat_inj.1 hci
  have hgs := getSlot_sim env hmod st g p.hash hs hm
  simp only [rcEntry, rl, z, asm, List.cons_append, List.nil_append]
  iterate 4 hstep [hh]
  have hz' : (BitVec.ofNat 32 p.hash.toNat == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hH] at this; exact hHz this
  simp only [hz', Bool.false_eq_true, if_false]
  refine MoveSim.skip_if ?_
  iterate 9 hstep [hfpm, hsh]
  refine Runs.cons (RunsI.call (getSlot_ftype hmod) hgs) ?_
  simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.length_cons, List.length_nil]
  have hS := (slotRead g p.hash).toNat_lt
  iterate 3 hstep
  simpa [rl, z] using h

end Seahaven.WebassemblyProof.RecProof
