import Seahaven.Wasm.Func6Rec

/-!
# Func 6: one iteration of the pile loop

* `depth_zero_sim` / `depth_pos_sim`: `pDepth` (an empty pile leaves the iteration);
* `test_skip` / `test_pass`: `pTest`, `movable & ~solvable = 0` leaves the iteration
  (`andnot_iff` bridges the 32-bit test to Lean's `UInt16` one).
-/

namespace Wasm.Func6Iter

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry Func6KS Func6Prologue Func6Comp
  Func6PileCode Func6Dest Func6Movable Func6Move Func6DrainSpec Func6Rec

theorem depth_zero_sim {σ} (env : Env σ) (st : Store σ) (P pile : Nat) (p : PosType) (ls : List Val)
    (hp : pile < 10) (hd : (p.pileDepth.get ⟨pile, hp⟩).toNat = 0) (rest : List Instr)
    (hlen : ls.length = 35) (hl12 : ls[12]? = some (.i32 (BitVec.ofNat 32 pile)))
    (hl27 : ls[27]? = some (.i32 (BitVec.ofNat 32 (P + 4))))
    (hpos : PosAt st.mem P p) (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) :
    Runs env (pDepth ++ rest) ⟨st, ls, []⟩ (.br 0, ⟨st, ls.set 4 (.i32 0#32), []⟩) := by
  have hdm := hpos.pileDepth pile hp
  simp only [u8, readLE_one] at hdm
  simp only [pDepth, List.cons_append, List.nil_append]
  kstep [hl12, hlen]
  kstep [hl27, hlen]
  kstep [hlen]
  rw [show pile + (P + 4) = P + 4 + pile by omega]
  kstep [hlen, hdm, show (p.pileDepth[pile]'hp).toNat = 0 from hd]
  kstep [hlen]
  kstep [hlen]
  exact Runs.br_if_taken (s := []) (v := 1#32) (by simp) (by decide)

theorem depth_pos_sim {σ} (env : Env σ) (st : Store σ) (P pile : Nat) (p : PosType) (ls : List Val)
    (hp : pile < 10) (hd : 0 < (p.pileDepth.get ⟨pile, hp⟩).toNat) (rest : List Instr) (r : Signal × Cfg σ)
    (hlen : ls.length = 35) (hl12 : ls[12]? = some (.i32 (BitVec.ofNat 32 pile)))
    (hl27 : ls[27]? = some (.i32 (BitVec.ofNat 32 (P + 4))))
    (hl32 : ls[32]? = some (.i32 (BitVec.ofNat 32 (P + 14))))
    (hpos : PosAt st.mem P p) (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (h : Runs env rest ⟨st, (ls.set 4 (.i32 (BitVec.ofNat 32 (p.pileDepth.get ⟨pile, hp⟩).toNat))).set 5
      (.i32 (BitVec.ofNat 32 (p.pileFlute.get ⟨pile, hp⟩).toNat)), []⟩ r) :
    Runs env (pDepth ++ rest) ⟨st, ls, []⟩ r := by
  have hdm := hpos.pileDepth pile hp
  simp only [u8, readLE_one] at hdm
  have hfm := hpos.pileFlute pile hp
  simp only [u8, readLE_one] at hfm
  simp only [pDepth, List.cons_append, List.nil_append]
  kstep [hl12, hlen]
  kstep [hl27, hlen]
  kstep [hlen]
  rw [show pile + (P + 4) = P + 4 + pile by omega]
  kstep [hlen, hdm]
  kstep [hlen]
  kstep [hlen]
  have hne := ofNat32_ne (a := (p.pileDepth[pile]'hp).toNat) (b := 0)
    (lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)) (by decide) (by show (p.pileDepth.get ⟨pile, hp⟩).toNat ≠ 0; omega)
  apply Runs.br_if_not (s := []) (by simp only [beq_iff_eq]; rw [if_neg (fun h => hne (h.trans rfl))])
  kstep [hl12, hlen]
  kstep [hl32, hlen]
  kstep [hlen]
  rw [show pile + (P + 14) = P + 14 + pile by omega]
  kstep [hlen, hfm]
  kstep [hlen]
  exact h

theorem andnot_bv (a b : BitVec 16) :
    (a.setWidth 32 &&& (b.setWidth 32 ^^^ 4294967295#32)) = (a &&& ~~~b).setWidth 32 := by
  ext i hi
  have h1 : (4294967295#32)[i]'hi = true := by
    rw [show (4294967295#32 : BitVec 32) = BitVec.allOnes 32 from by decide, BitVec.getElem_allOnes]
  simp [BitVec.getElem_setWidth, BitVec.getElem_and, BitVec.getElem_xor]
  by_cases h16 : i < 16
  · simp [h16, h1]
  · simp [h16]
    intro h
    exact absurd h (by simp [BitVec.getLsbD_of_ge a i (by omega)])

theorem andnot_iff (a b : UInt16) :
    (BitVec.ofNat 32 a.toNat &&& (BitVec.ofNat 32 b.toNat ^^^ 4294967295#32) = 0#32) ↔ (a &&& ~~~b = 0) := by
  have ea : BitVec.ofNat 32 a.toNat = a.toBitVec.setWidth 32 := by apply BitVec.eq_of_toNat_eq; simp
  have eb : BitVec.ofNat 32 b.toNat = b.toBitVec.setWidth 32 := by apply BitVec.eq_of_toNat_eq; simp
  rw [ea, eb, andnot_bv]
  constructor
  · intro h
    apply UInt16.toBitVec_inj.1
    have := congrArg BitVec.toNat h
    simp at this
    rw [Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)] at this
    apply BitVec.eq_of_toNat_eq
    simpa using this
  · intro h
    have h2 : a.toBitVec &&& ~~~b.toBitVec = 0#16 := by
      have := congrArg UInt16.toBitVec h; simpa using this
    rw [h2]; rfl

theorem test_skip {σ} (env : Env σ) (st : Store σ) (mv w : UInt16) (ls : List Val) (rest : List Instr)
    (hlen : ls.length = 35) (hl9 : ls[9]? = some (.i32 (BitVec.ofNat 32 w.toNat)))
    (hz : mv &&& ~~~w = 0) :
    Runs env (pTest ++ rest) ⟨st, ls, [.i32 (BitVec.ofNat 32 mv.toNat)]⟩
      (.br 0, ⟨st, ls.set 34 (.i32 (BitVec.ofNat 32 mv.toNat)), []⟩) := by
  simp only [pTest, List.cons_append, List.nil_append]
  kstep [hlen]
  kstep [hl9, hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  rw [(andnot_iff mv w).2 hz]
  kstep [hlen]
  exact Runs.br_if_taken (s := []) (v := 1#32) (by simp) (by decide)

theorem test_pass {σ} (env : Env σ) (st : Store σ) (mv w : UInt16) (ls : List Val) (rest : List Instr)
    (r : Signal × Cfg σ)
    (hlen : ls.length = 35) (hl9 : ls[9]? = some (.i32 (BitVec.ofNat 32 w.toNat)))
    (hz : ¬ mv &&& ~~~w = 0)
    (h : Runs env rest ⟨st, ls.set 34 (.i32 (BitVec.ofNat 32 mv.toNat)), []⟩ r) :
    Runs env (pTest ++ rest) ⟨st, ls, [.i32 (BitVec.ofNat 32 mv.toNat)]⟩ r := by
  simp only [pTest, List.cons_append, List.nil_append]
  kstep [hlen]
  kstep [hl9, hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hlen]
  have hne := fun h => hz ((andnot_iff mv w).1 h)
  kstep [hlen]
  apply Runs.br_if_not (s := []) (by simp only [beq_iff_eq]; rw [if_neg (fun h0 => hne (h0.trans rfl))])
  exact h

end Wasm.Func6Iter
