import Seahaven.WebassemblyProof.RecLean
import Seahaven.Webassembly.Copy

/-!
# `recCheck` refines `Solver.recCheckSolvable`

`RecContract env n`: for positions with `DepthSum < n`, calling `recCheck` on the slot at `P`
returns Lean's value, leaves the memo table holding Lean's new table, and writes nothing but the
memo table and `[P + 36, P + 48 n)` (this level's `possibleKings` and the children's slots).
Proved by induction on `n`.
-/

namespace Seahaven.WebassemblyProof.RecProof

open Wasm Solver SolverSpec Seahaven.Webassembly Layout Code Asm CleanupPileSim MoveAcesSim
  DrainSim SlotProof RecLean KingSpaceSim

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
  simp only [rcEntry, z, asm, List.cons_append, List.nil_append]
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

/-- The closure info's configurations stay inside `grlex2bits`, at most 8 of them. -/
theorem ci_bits (q : PosType) :
    (closureInfoOf q).shiftValue.toNat + (closureInfoOf q).numBits.toNat ≤ 16 ∧
      (closureInfoOf q).numBits.toNat ≤ 8 := by
  unfold closureInfoOf
  have hh : ∀ f : Fin 11, (closureInfos.get f).shiftValue.toNat + (closureInfos.get f).numBits.toNat ≤ 16 ∧
      (closureInfos.get f).numBits.toNat ≤ 8 := by decide
  exact hh _

theorem ci_shift_lt (q : PosType) : (closureInfoOf q).shiftValue.toNat < 16 := by
  unfold closureInfoOf
  have hh : ∀ f : Fin 11, (closureInfos.get f).shiftValue.toNat < 16 := by decide
  exact hh _

theorem closureInfoOf_eq (p : PosType) (hfp : p.freePiles.toNat ≤ 10) :
    closureInfoOf p = closureInfos[p.freePiles.toNat]'(by omega) := by
  simp only [closureInfoOf, Nat.min_eq_left hfp]; rfl

/-- The search's prologue: king spaces, `allkings`, the component, the loop's locals. -/
theorem rc_pre {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ) (P : Nat)
    (p : PosType) (g : Globals) (ki : KingInfo) (comp : UInt8) (hs : st.mem.size = 2162688)
    (hP : 2098816 ≤ P) (hPs : P + 48 ≤ 2162688) (hpos : PosAt st.mem P p) (htab : TablesAt st.mem)
    (hfp : p.freePiles.toNat ≤ 10)
    (hki : computeKingSpaces (closureInfoOf p).shiftValue (closureInfoOf p).numBits p g = .ok ki g)
    (hcomp : computeComponentKingBits p g = .ok comp g) (H cached : Nat) :
    ∃ M1, OutsideKI P st.mem M1 ∧ KIAt M1 P ki ∧
      Runs env rcPre ⟨st, rl P H (p.freePiles.toNat * 3) (closureInfoOf p).shiftValue.toNat 0 0 0 0
          z z z z 0 z z z cached, []⟩
        (.normal, ⟨{ st with mem := M1 }, rl P H (p.freePiles.toNat * 3)
          (closureInfoOf p).shiftValue.toNat (ki.possibleKings.get 0).toNat comp.toNat 0 0
          z z z z (P + 48) z z z cached, []⟩) := by
  have hco := closureInfoOf_eq p hfp
  have hci := (htab.closureInfos p.freePiles.toNat (by omega)).2.1
  simp only [u8, readLE_one, closureInfosAddr] at hci
  have hnb : st.mem.get! (p.freePiles.toNat * 3 + 1041) = (closureInfoOf p).numBits := by
    rw [show p.freePiles.toNat * 3 + 1041 = 1040 + 3 * p.freePiles.toNat + 1 by omega, hco]
    exact UInt8.toNat_inj.1 hci
  obtain ⟨M1, -, hcallK, hkiat, hO1⟩ := KingSpaceSim.kingSpaces_sim env hmod st g p P
    (closureInfoOf p).shiftValue (closureInfoOf p).numBits (ci_bits p).1 (ci_bits p).2 hs htab hpos hP
    (by rw [memBytes_eq]; omega) hki
  have htab1 := hO1.tables htab hP
  have hpos1 := hO1.pos hpos
  have hs1 : M1.size = 2162688 := by rw [hO1.1, hs]
  obtain ⟨-, hcallC⟩ := ComponentSim.component_sim env hmod { st with mem := M1 } g p P hs1 htab1
    hpos1 hP (by rw [memBytes_eq]; omega) hcomp
  have hk0 : M1.get! (P + 36) = ki.possibleKings[0] := by
    have := hkiat 0 (by decide); simpa using this
  refine ⟨M1, hO1, hkiat, ?_⟩
  simp only [rcPre, rl, z, asm]
  iterate 4 hstep [hnb]
  refine Runs.cons (RunsI.call (KingSpaceSim.kingSpaces_ftype hmod) hcallK) ?_
  simp only [List.drop, List.reverse_nil, List.nil_append,
    List.length_cons, List.length_nil]
  iterate 4 hstep [hk0]
  refine Runs.cons (RunsI.call (ComponentSim.component_ftype hmod) hcallC) ?_
  simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.length_cons, List.length_nil]
  iterate 9 hstep
  exact Runs.nil _

/-- An empty pile: the iteration ends at once. -/
theorem rt_empty {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P H ci sh allk comp w i : Nat)
    (x8 x9 x10 x11 x13 x14 x15 : Val) (p : PosType) (hs : M.size = 2162688) (hP : 2098816 ≤ P)
    (hPs : P + 36 ≤ 2162688) (hpos : PosAt M P p) (hi : i < 10) (hd : p.pileDepth[i]'hi = 0) :
    Runs env rcTest ⟨{ st with mem := M }, rl P H ci sh allk comp w i x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩
      (.br 0, ⟨{ st with mem := M }, rl P H ci sh allk comp w i x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩) := by
  have hdm : M.get! (P + i + 4) = 0 := by
    rw [show P + i + 4 = P + 4 + i by omega, hpos.get_pileDepth hi, hd]
  simp only [rcTest, rl, asm]
  iterate 5 hstep [hdm]
  exact Runs.br_if_taken rfl (by decide)

/-- A non-empty pile: the pre-test, destination and movable configurations, then the test.
Without a new bit the pile is skipped (`br 0`), by the pre-test or by the test proper, so
the `to` and `mov` locals are left unspecified; with a new bit (`hpre`: then the pre-test
passes) the code computes Lean's destination and movable configurations. -/
theorem rt_moves {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (M : ByteArray) (P H ci allk comp i : Nat) (w : UInt16) (x8 x9 x10 x11 x13 x14 x15 : Val)
    (g1 : Globals) (p : PosType) (ki : KingInfo) (tp : UInt8) (mv : UInt16)
    (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 48 ≤ 2162688) (hpos : PosAt M P p)
    (hkiat : KIAt M P ki) (htab : TablesAt M) (hlay : LayoutAt M g1) (hreal : RealCards g1)
    (hpiles : PileIdx g1) (hi : i < 10) (hd : 0 < (p.pileDepth[i]'hi).toNat)
    (hfl1 : 1 ≤ (p.pileFlute[i]'hi).toNat)
    (hgd : getDestination p (UInt32.ofNat i) g1 = .ok tp g1)
    (hgm : getMovable ki (closureInfoOf p).shiftValue (p.pileFlute[i]'hi) tp g1 = .ok mv g1)
    (hpre : mv &&& ~~~w ≠ 0 → ∃ h5 : (p.pileFlute[i]'hi).toNat ≤ 5,
      (ki.possibleKings.get ⟨(p.pileFlute[i]'hi).toNat - 1, by omega⟩).toUInt16 &&& ~~~w ≠ 0) :
    let c' : Cfg σ := ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat allk comp
      w.toNat i (.i32 (BitVec.ofNat 32 (p.pileFlute[i]'hi).toNat)) (.i32 (BitVec.ofNat 32 tp.toNat))
      (.i32 (BitVec.ofNat 32 mv.toNat)) x11 (P + 48) x13 x14 x15 255, []⟩
    (mv &&& ~~~w = 0 → ∃ y9 y10 : Val, Runs env rcTest ⟨{ st with mem := M }, rl P H ci
        (closureInfoOf p).shiftValue.toNat allk comp w.toNat i x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩
        (.br 0, ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat allk comp
          w.toNat i (.i32 (BitVec.ofNat 32 (p.pileFlute[i]'hi).toNat)) y9 y10 x11 (P + 48) x13 x14 x15 255,
          []⟩)) ∧
    (mv &&& ~~~w ≠ 0 → Runs env rcTest ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat
        allk comp w.toNat i x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩ (.normal, c')) := by
  intro c'
  have hiu : (UInt32.ofNat i).toNat = i := ofNat_pile_toNat hi
  have hdm : M.get! (P + i + 4) = p.pileDepth[i]'hi := by
    rw [show P + i + 4 = P + 4 + i by omega, hpos.get_pileDepth hi]
  have hfm : M.get! (P + i + 14) = p.pileFlute[i]'hi := by
    rw [show P + i + 14 = P + 14 + i by omega, hpos.get_pileFlute hi]
  have hdz : (p.pileDepth[i]'hi).toNat ≠ 0 := by omega
  have hgdc := GetDestSim.getDest_sim env hmod { st with mem := M } g1 p P (UInt32.ofNat i) hlay hpos
    hreal hpiles hP (by rw [memBytes_eq]; omega) (by rw [hiu]; exact hi) hgd
  rw [hiu] at hgdc
  have hgmc := MoveSim.getMovable_sim env hmod { st with mem := M } g1 P ki (closureInfoOf p).shiftValue
    (p.pileFlute[i]'hi) tp hs htab hkiat hP (by rw [memBytes_eq]; omega) (ci_shift_lt p) hgm
  have hd8 := (p.pileDepth[i]'hi).toNat_lt
  have hf8 := (p.pileFlute[i]'hi).toNat_lt
  have hz : (BitVec.ofNat 32 (p.pileDepth[i]'hi).toNat == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact hdz this
  have hw := w.toNat_lt
  have hmv := mv.toNat_lt
  -- the head: the empty-pile test and the flute length
  have head : ∀ r, Runs env [.local_get 8, .i32_const (UInt32.ofNat 5), .rel .i32 .gt_u, .br_if 0,
        .local_get 0, .local_get 8, .binop .i32 .add, .load .i32 .w8 false ⟨0, 35⟩, .local_get 6,
        .i32_const (UInt32.ofNat 4294967295), .binop .i32 .xor, .binop .i32 .and, .eqz .i32, .br_if 0,
        .local_get 0, .local_get 7, .call fGetDest, .local_set 9,
        .local_get 0, .local_get 3, .local_get 8, .local_get 9, .call fGetMovable, .local_set 10,
        .local_get 10, .local_get 6, .i32_const (UInt32.ofNat 4294967295),
        .binop .i32 .xor, .binop .i32 .and, .eqz .i32, .br_if 0]
      ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat allk comp w.toNat i
        (.i32 (BitVec.ofNat 32 (p.pileFlute[i]'hi).toNat)) x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩ r →
      Runs env rcTest ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat
        allk comp w.toNat i x8 x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩ r := by
    intro r h
    simp only [rcTest, rl, asm]
    iterate 5 hstep [hdm]
    rw [hz]
    simp only [Bool.false_eq_true, if_false]
    refine Runs.br_if_not rfl ?_
    iterate 5 hstep [hfm]
    simpa [rl, asm] using h
  -- the old path, once the pre-test has passed
  have tail : ∀ r, Runs env [.local_get 10, .local_get 6, .i32_const (UInt32.ofNat 4294967295),
        .binop .i32 .xor, .binop .i32 .and, .eqz .i32, .br_if 0] c' r →
      Runs env [.local_get 0, .local_get 7, .call fGetDest, .local_set 9,
        .local_get 0, .local_get 3, .local_get 8, .local_get 9, .call fGetMovable, .local_set 10,
        .local_get 10, .local_get 6, .i32_const (UInt32.ofNat 4294967295),
        .binop .i32 .xor, .binop .i32 .and, .eqz .i32, .br_if 0]
      ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat allk comp w.toNat i
        (.i32 (BitVec.ofNat 32 (p.pileFlute[i]'hi).toNat)) x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩ r := by
    intro r h
    simp only [rl]
    iterate 2 hstep
    refine Runs.cons (RunsI.call (GetDestSim.getDest_ftype hmod) hgdc.2) ?_
    simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.length_cons, List.length_nil]
    iterate 5 hstep
    refine Runs.cons (RunsI.call (MoveSim.getMovable_ftype hmod) hgmc.2) ?_
    simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.length_cons, List.length_nil]
    hstep
    exact h
  -- the final test
  have fin0 : mv &&& ~~~w = 0 → Runs env [.local_get 10, .local_get 6, .i32_const (UInt32.ofNat 4294967295),
        .binop .i32 .xor, .binop .i32 .and, .eqz .i32, .br_if 0] c' (.br 0, c') := by
    intro h0
    have ht : (BitVec.ofNat 32 mv.toNat &&& (BitVec.ofNat 32 w.toNat ^^^ 4294967295#32) == 0) = true := by
      rw [beq_iff_eq]; exact (andnot_iff mv w).2 h0
    simp only [c', rl]
    iterate 6 hstep
    rw [ht]
    exact Runs.br_if_taken rfl (by decide)
  have fin1 : mv &&& ~~~w ≠ 0 → Runs env [.local_get 10, .local_get 6, .i32_const (UInt32.ofNat 4294967295),
        .binop .i32 .xor, .binop .i32 .and, .eqz .i32, .br_if 0] c' (.normal, c') := by
    intro h0
    have ht : (BitVec.ofNat 32 mv.toNat &&& (BitVec.ofNat 32 w.toNat ^^^ 4294967295#32) == 0) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => h0 ((andnot_iff mv w).1 h)
    simp only [c', rl]
    iterate 6 hstep
    rw [ht]
    simp only [Bool.false_eq_true, if_false]
    exact Runs.br_if_not rfl (Runs.nil _)
  -- the pre-test, as the code computes it
  have pret : ∀ (h5 : (p.pileFlute[i]'hi).toNat ≤ 5) (b : Bool),
      ((ki.possibleKings.get ⟨(p.pileFlute[i]'hi).toNat - 1, by omega⟩).toUInt16 &&& ~~~w = 0 ↔ b = true) →
      ∀ rest r, (b = false → Runs env rest ⟨{ st with mem := M }, rl P H ci
          (closureInfoOf p).shiftValue.toNat allk comp w.toNat i
          (.i32 (BitVec.ofNat 32 (p.pileFlute[i]'hi).toNat)) x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩ r) →
        (b = true → r = (.br 0, ⟨{ st with mem := M }, rl P H ci
          (closureInfoOf p).shiftValue.toNat allk comp w.toNat i
          (.i32 (BitVec.ofNat 32 (p.pileFlute[i]'hi).toNat)) x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩)) →
      Runs env ([.local_get 8, .i32_const (UInt32.ofNat 5), .rel .i32 .gt_u, .br_if 0,
        .local_get 0, .local_get 8, .binop .i32 .add, .load .i32 .w8 false ⟨0, 35⟩, .local_get 6,
        .i32_const (UInt32.ofNat 4294967295), .binop .i32 .xor, .binop .i32 .and, .eqz .i32, .br_if 0] ++ rest)
      ⟨{ st with mem := M }, rl P H ci (closureInfoOf p).shiftValue.toNat allk comp w.toNat i
        (.i32 (BitVec.ofNat 32 (p.pileFlute[i]'hi).toNat)) x9 x10 x11 (P + 48) x13 x14 x15 255, []⟩ r := by
    intro h5 b hb rest r hf ht
    have hk : M.get! (P + (p.pileFlute[i]'hi).toNat + 35) =
        ki.possibleKings.get ⟨(p.pileFlute[i]'hi).toNat - 1, by omega⟩ := by
      rw [show P + (p.pileFlute[i]'hi).toNat + 35 = P + 36 + ((p.pileFlute[i]'hi).toNat - 1) by omega]
      exact hkiat _ (by omega)
    have hpk := (ki.possibleKings.get ⟨(p.pileFlute[i]'hi).toNat - 1, by omega⟩).toNat_lt
    have hai := andnot_iff (ki.possibleKings.get ⟨(p.pileFlute[i]'hi).toNat - 1, by omega⟩).toUInt16 w
    rw [UInt8.toNat_toUInt16] at hai
    simp only [rl, List.cons_append, List.nil_append]
    iterate 3 hstep
    simp only [show ¬ (p.pileFlute[i]'hi).toNat > 5 by omega, decide_false, Bool.false_eq_true, if_false]
    refine Runs.br_if_not rfl ?_
    iterate 9 hstep [hk]
    cases b with
    | true =>
      have he : (BitVec.ofNat 32 (ki.possibleKings.get ⟨(p.pileFlute[i]'hi).toNat - 1, by omega⟩).toNat &&&
          (BitVec.ofNat 32 w.toNat ^^^ 4294967295#32) == 0) = true := by
        rw [beq_iff_eq]; exact hai.2 (hb.2 rfl)
      rw [he, ht rfl]
      exact Runs.br_if_taken rfl (by decide)
    | false =>
      have he : (BitVec.ofNat 32 (ki.possibleKings.get ⟨(p.pileFlute[i]'hi).toNat - 1, by omega⟩).toNat &&&
          (BitVec.ofNat 32 w.toNat ^^^ 4294967295#32) == 0) = false := by
        rw [beq_eq_false_iff_ne]; exact fun h => absurd (hb.1 (hai.1 h)) (by simp)
      rw [he]
      simp only [Bool.false_eq_true, if_false]
      exact Runs.br_if_not rfl (hf rfl)
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · by_cases h5 : (p.pileFlute[i]'hi).toNat ≤ 5
    · by_cases hpk : (ki.possibleKings.get ⟨(p.pileFlute[i]'hi).toNat - 1, by omega⟩).toUInt16 &&& ~~~w = 0
      · exact ⟨x9, x10, head _ (pret h5 true (by simp [hpk]) _ _ (by simp) (fun _ => rfl))⟩
      · exact ⟨_, _, head _ (pret h5 false (by simp [hpk]) _ _ (fun _ => tail _ (fin0 h0)) (by simp))⟩
    · refine ⟨x9, x10, head _ ?_⟩
      simp only [rl]
      iterate 3 hstep
      simp only [show (p.pileFlute[i]'hi).toNat > 5 by omega, decide_true, if_true]
      exact Runs.br_if_taken rfl (by decide)
  · obtain ⟨h5, hpk⟩ := hpre h0
    exact head _ (pret h5 false (by simp [hpk]) _ _ (fun _ => tail _ (fin1 h0)) (by simp))

/-- The new `solvable` as the code computes it. -/
def solW (w comp mv fk cs nsh noff sh : Nat) : Nat :=
  let cs1 := cs &&& (fk / 2 ^ (nsh % 16))
  let mv1 := mv &&& ((subsetTable.toArray.getD (noff + cs1) 0).toNat / 2 ^ (sh % 16))
  w ||| (if mv1 &&& comp = 0 then mv1 else mv1 ||| comp)

/-- The move and the recursion of one pile, given the two calls: the new `solvable` is `solW`,
and `br 2` leaves the pile loop when it reaches `allkings`. -/
theorem rr_run {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (M M2 M3 : ByteArray) (P H ci sh allk comp w i fl tp mv : Nat) (x11 x13 x14 x15 : Val)
    (fk cs : UInt16) (nfp nsh noff : UInt8)
    (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 48 + 48 ≤ 2162688)
    (hmv : mv < 65536) (hw : w < 65536) (hcomp : comp < 256)
    (hsh : sh < 16) (hallk : allk < 256)
    (hmove : Calls env fMove [.i32 (BitVec.ofNat 32 (P + 48)), .i32 (BitVec.ofNat 32 i),
      .i32 (BitVec.ofNat 32 tp)] { st with mem := copyBytes M (P + 48) P 36 }
      ([.i32 (BitVec.ofNat 32 fk.toNat)], { st with mem := M2 }))
    (hnfp : M2.get! (P + 48 + 33) = nfp) (hs2 : M2.size = 2162688) (hs3 : M3.size = 2162688)
    (hnfp11 : nfp.toNat ≤ 10)
    (hrec : Calls env fRecCheck [.i32 (BitVec.ofNat 32 (P + 48))] { st with mem := M2 }
      ([.i32 (BitVec.ofNat 32 cs.toNat)], { st with mem := M3 }))
    (hnsh : M3.get! (nfp.toNat * 3 + 1040) = nsh) (hnsh16 : nsh.toNat < 16) (hnoff : M3.get! (nfp.toNat * 3 + 1042) = noff)
    (h100 : noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ (nsh.toNat % 16)) < 100)
    (hsub : readLE M3 ((noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ (nsh.toNat % 16))) * 2 + 1088) 2 =
      (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ (nsh.toNat % 16))) 0).toNat) :
    ∃ x14' x15' : Val, Runs env rcRec ⟨{ st with mem := M }, rl P H ci sh allk comp w i
        (.i32 (BitVec.ofNat 32 fl)) (.i32 (BitVec.ofNat 32 tp)) (.i32 (BitVec.ofNat 32 mv)) x11 (P + 48)
        x13 x14 x15 255, []⟩
      (if solW w comp mv fk.toNat cs.toNat nsh.toNat noff.toNat sh = allk then .br 2 else .normal,
        ⟨{ st with mem := M3 }, rl P H ci sh allk comp (solW w comp mv fk.toNat cs.toNat nsh.toNat noff.toNat sh)
          i (.i32 (BitVec.ofNat 32 fl)) (.i32 (BitVec.ofNat 32 tp)) (.i32 (BitVec.ofNat 32 mv))
          (.i32 (BitVec.ofNat 32 fk.toNat)) (P + 48) (.i32 (BitVec.ofNat 32 (nfp.toNat * 3))) x14' x15' 255, []⟩) := by
  have e16 : nsh.toNat % 16 = nsh.toNat := Nat.mod_eq_of_lt hnsh16
  simp only [e16] at h100 hsub ⊢
  have hfk := fk.toNat_lt
  have hcs := cs.toNat_lt
  have hdiv : fk.toNat / 2 ^ nsh.toNat < 65536 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hfk
  have hcs1 : cs.toNat &&& fk.toNat / 2 ^ nsh.toNat < 65536 := Nat.lt_of_le_of_lt Nat.and_le_left hcs
  have hoff := noff.toNat_lt
  have hSl : (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat
      < 65536 := UInt16.toNat_lt _
  have hSd : (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat
      / 2 ^ sh < 65536 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hSl
  have hm1 : mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat
      / 2 ^ sh < 65536 := Nat.lt_of_le_of_lt Nat.and_le_left hmv
  refine ⟨.i32 (BitVec.ofNat 32 (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)),
    .i32 (BitVec.ofNat 32 (if (mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) &&& comp = 0 then (mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) else (mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) ||| comp)), ?_⟩
  simp only [rcRec, rl, asm]
  iterate 3 hstep
  refine Runs.step ?_
  rw [execSimple_copy (by simp; omega) (by simp; omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show P + 48 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show P < 2 ^ 32 by omega), show (36 : Nat) % 2 ^ 32 = 36 from rfl]
  iterate 3 hstep
  refine Runs.cons (RunsI.call (MoveProof.move_ftype hmod) hmove) ?_
  simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.length_cons, List.length_nil]
  iterate 7 hstep [hnfp]
  refine Runs.cons (RunsI.call (recCheck_ftype hmod) hrec) ?_
  simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.length_cons, List.length_nil]
  iterate 13 hstep [hnsh, hnoff]
  iterate 3 hstep [hsub]
  iterate 7 hstep
  have hsw : solW w comp mv fk.toNat cs.toNat nsh.toNat noff.toNat sh =
      w ||| (if (mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) &&& comp = 0
        then mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh
        else (mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) ||| comp) := by
    simp only [solW, Nat.mod_eq_of_lt hsh, e16]
  have hm2 : (mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) ||| comp < 65536 :=
    Nat.or_lt_two_pow (n := 16) hm1 (by omega)
  rw [hsw]
  by_cases hc : (mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) &&& comp = 0
  · simp only [hc, if_true]
    refine MoveSim.skip_if ?_
    have hor : w ||| (mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) < 65536 := Nat.or_lt_two_pow (n := 16) hw (by omega)
    iterate 7 hstep
    by_cases he : (w ||| (mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh)) = allk
    · simp only [he, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
    · simp only [he, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)
  · simp only [hc, if_false]
    have hv : BitVec.ofNat 32 ((mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) &&& comp) ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.lt_of_le_of_lt (@Nat.and_le_right (mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) comp) hcomp; omega)] at this
      exact hc this
    refine Runs.if_then (c1 := ?c1) rfl hv ?thn ?rest
    case thn =>
      iterate 4 hstep
      exact Runs.nil _
    have hor : w ||| ((mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) ||| comp) < 65536 := Nat.or_lt_two_pow (n := 16) hw (by omega)
    iterate 7 hstep
    by_cases he : (w ||| ((mv &&& (subsetTable.toArray.getD (noff.toNat + (cs.toNat &&& fk.toNat / 2 ^ nsh.toNat)) 0).toNat / 2 ^ sh) ||| comp)) = allk
    · simp only [he, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
    · simp only [he, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)

end Seahaven.WebassemblyProof.RecProof
