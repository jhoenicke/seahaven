import Seahaven.WebassemblyProof.RecLean
import Seahaven.GetMovableSpec

/-!
# The pre-test of the pile loop

Before asking for the destination, the code tests whether `possibleKings[fluteLen - 1]` has a
bit that `solvable` lacks.  Whatever the destination, `getMovable` answers a subset of that
entry (`getMovable_cells` with `KingInfoCorrect`), so a pile failing the pre-test is one whose
move cannot add anything: Lean's iteration yields `solvable` unchanged.
-/

namespace Seahaven.WebassemblyProof.PreTest

open Solver SolverSpec Rules

theorem andnot_ne_zero (a b : UInt16) :
    a &&& ~~~b ≠ 0 ↔ ∃ j, j < 16 ∧ a.toNat.testBit j = true ∧ b.toNat.testBit j = false := by
  have key : ∀ j (hj : j < 16), (a &&& ~~~b).toBitVec[j] = (a.toNat.testBit j && !b.toNat.testBit j) := by
    intro j hj
    rw [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getElem_and, BitVec.getElem_not,
      BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
    rfl
  constructor
  · intro h
    by_contra hc
    apply h
    apply UInt16.toBitVec_inj.1
    apply BitVec.eq_of_getElem_eq
    intro j hj
    rw [key j hj]
    simp only [UInt16.toBitVec_zero, BitVec.getElem_zero]
    cases ha : a.toNat.testBit j <;> cases hb : b.toNat.testBit j <;> simp_all
  · rintro ⟨j, hj, ha, hb⟩ h0
    have := key j hj
    rw [h0, ha, hb] at this
    simp at this

/-- **The pre-test passes whenever the move adds something.**  If the move found by
`getMovable` has a bit that `solvable` lacks, then the flute has at most five cards and
`possibleKings[fluteLen - 1]` has such a bit too. -/
theorem pre_ok {g : Globals} {p : PosType} {ki : KingInfo} (hchar : KingInfoCorrect p ki)
    {fl tp : UInt8} {mv w : UInt16} (h1 : 1 ≤ fl.toNat)
    (hmv : EStateM.run (getMovable ki (closureInfoOf p).shiftValue fl tp) g = .ok mv g)
    (hloc : LocalMask p mv) (hnew : mv &&& ~~~w ≠ 0) :
    ∃ h5 : fl.toNat ≤ 5, (ki.possibleKings.get ⟨fl.toNat - 1, by omega⟩).toUInt16 &&& ~~~w ≠ 0 := by
  obtain ⟨j, hj16, hmj, hwj⟩ := (andnot_ne_zero mv w).1 hnew
  have hjn : j < (closureInfoOf p).numBits.toNat := by
    by_contra h
    have hlt : mv.toNat < 2 ^ j :=
      lt_of_lt_of_le hloc (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at hmj
    exact absurd hmj (by simp)
  have hmin : min j 15 = j := Nat.min_eq_left (by omega)
  have hbit : BitSet mv ⟨min j 15, by omega⟩ := by
    rw [BitSet_toNat]; simpa only [hmin] using hmj
  obtain ⟨h5, hcol, hext, hking⟩ := getMovable_cells hchar h1 hmv hjn hbit
  have haff : ((fl.toNat - 1 : Nat) : Int) ≤ freeCellsOf p (globalCfg (closureInfoOf p) j) := by
    by_cases h10 : tp.toNat < 10
    · exact hcol h10
    by_cases h14 : tp.toNat < 14
    · obtain ⟨su, hsu⟩ : ∃ su : Suit, tp.toNat - 10 = suitToNat su := by
        have h4 : tp.toNat - 10 = 0 ∨ tp.toNat - 10 = 1 ∨ tp.toNat - 10 = 2 ∨ tp.toNat - 10 = 3 := by
          omega
        rcases h4 with h | h | h | h
        · exact ⟨Suit.clubs, by simp [h]⟩
        · exact ⟨Suit.diamonds, by simp [h]⟩
        · exact ⟨Suit.hearts, by simp [h]⟩
        · exact ⟨Suit.spades, by simp [h]⟩
      by_cases hc : CfgBitSet (globalCfg (closureInfoOf p) j) su
      · have := (hking su h10 h14 hsu).1 hc; omega
      · exact (hking su h10 h14 hsu).2 hc
    · have := hext h14; omega
  refine ⟨h5, (andnot_ne_zero _ w).2 ⟨j, hj16, ?_, hwj⟩⟩
  have := (hchar (fl.toNat - 1) (by omega) j hjn).2 haff
  rw [BitSet_toNat] at this
  simpa only [hmin, UInt8.toNat_toUInt16] using this

end Seahaven.WebassemblyProof.PreTest
