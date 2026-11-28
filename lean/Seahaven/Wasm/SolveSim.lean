import Seahaven.MathlibImports
import Wasm.Step
import Seahaven.Wasm.SolverCode8
import Seahaven.Wasm.SolverLayout

/-!
# The wasm `solve` (function 8) refines `Solver.solve` — work in progress

Function 8 inlines `SolverConvertFromPilesKings` (with the 10 calls of
function 2 and a second, inlined copy of `SolverCleanupPile` inside the
`moveAces` drain) and calls function 6 for the recursion.  It is cut into the
segments of `SolverCode8`; this file proves them one at a time.

Frame: `F = SP - 48` (global 0 on entry is `SP`); `result[12]` at `F`, the
`SolverPosType` struct at `F + 12`.
-/

namespace Wasm.SolveSim

open Wasm SolverLayout SolverCode8

set_option linter.unusedSimpArgs false

/-! ## Memory helpers -/

theorem byte_of_readLE (m : ByteArray) (a n k : Nat) (hk : k < n) :
    UInt8.ofNat (readLE m a n >>> (8 * k)) = m.get! (a + k) := by
  apply UInt8.toNat_inj.1
  rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact readLE_byte m a n k hk

theorem copy_byte {m m' : ByteArray} {a b n c : Nat} (h1 : a ≤ c) (h2 : c < a + n)
    (hm : a + n ≤ m.size) :
    (writeLE m a n (readLE m' b n)).get! c = m'.get! (b + (c - a)) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = a + k := ⟨c - a, by omega⟩
  rw [writeLE_get!_inside (by omega) hm, byte_of_readLE _ _ _ _ (by omega)]
  congr 1; omega

/-! ## The prologue -/

set_option maxHeartbeats 4000000 in
theorem prologue_runs {σ} (env : Env σ) (st : Store σ) (SP e len : Nat)
    (hSP : 2099400 + 48 ≤ SP) (hSP2 : SP ≤ 2164848) (he : SP ≤ e) (he2 : e + 11 ≤ st.mem.size)
    (hsz : st.mem.size < 2 ^ 32) (hlen : len < 2 ^ 32)
    (hd : ∀ i, i < 10 → (st.mem.get! (e + i)).toNat ≤ 5) :
    ∃ (M : ByteArray) (ls : List Val),
      Runs env f8pro
        ⟨{ st with globals := #[.i32 (BitVec.ofNat 32 SP)] },
         [.i32 (BitVec.ofNat 32 e), .i32 (BitVec.ofNat 32 len)] ++ List.replicate 24 (Val.i32 0), []⟩
        (.normal, ⟨{ st with mem := M, globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] }, ls, []⟩) ∧
      ls.length = 26 ∧ ls[2]? = some (.i32 (BitVec.ofNat 32 (SP - 48))) ∧
      ls[4]? = some (.i32 (BitVec.ofNat 32 (SP - 48 + 16))) ∧ ls[5]? = some (.i32 (BitVec.ofNat 32 0)) ∧
      ls[7]? = some (.i32 (BitVec.ofNat 32 (0 * 16 + 14))) ∧
      ls[13]? = some (.i32 (BitVec.ofNat 32 (SP - 48 + 36))) ∧
      ls[15]? = some (.i32 (BitVec.ofNat 32 (SP - 48 + 40))) ∧
      M.size = st.mem.size ∧
      (∀ a, a < SP - 48 ∨ SP ≤ a → a < 2098804 ∨ 2098812 ≤ a → M.get! a = st.mem.get! a) ∧
      readLE M 2098804 4 = 0 ∧ readLE M 2098808 4 = 0 ∧
      (∀ k, k < 11 → M.get! (SP - 48 + k) = st.mem.get! (e + k)) ∧
      (∀ i, i < 10 → M.get! (SP - 48 + 16 + i) = st.mem.get! (e + i)) ∧
      (∀ i, i < 10 → M.get! (SP - 48 + 26 + i) = 1) ∧
      (M.get! (SP - 48 + 44)).toNat = 52 - ∑ i : Fin 10, (st.mem.get! (e + i)).toNat ∧
      M.get! (SP - 48 + 45) = 0 ∧ M.get! (SP - 48 + 46) = 0 ∧
      readLE M (SP - 48 + 12) 4 = (∑ i : Fin 10, (st.mem.get! (e + i)).toNat * 6 ^ (i : Nat)) % 2 ^ 32 := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨?run, ?facts⟩
  case run =>
    simp only [f8pro, List.replicate, List.cons_append, List.nil_append]
    repeat wstep
    exact Runs.nil _
  case facts =>
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, ?frame, ?hit, ?miss, ?res, ?pd, ?pf, ?us, ?fp, ?ba,
    ?hash⟩
  case frame =>
    intro a h1 h2
    simp (disch := wdisch) only [ByteArray.get!_set!_ne, writeLE_get!_outside]
  case hit =>
    simp (disch := wdisch) only [readLE_set!_out, readLE_writeLE_disjoint]
    rw [readLE_writeLE_four (by simp; omega)]
  case miss =>
    simp (disch := wdisch) only [readLE_set!_out, readLE_writeLE_disjoint]
    rw [readLE_writeLE_four (by simp; omega)]
  case pd =>
    intro i hi
    interval_cases i <;>
    simp (disch := wdisch) only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, ByteArray.get!_set!_ne,
      ByteArray.get!_set!_same, writeLE_get!_outside, UInt8.ofNat_toNat]
  case pf =>
    intro i hi
    interval_cases i <;>
    simp (disch := wdisch) only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, ByteArray.get!_set!_ne,
      ByteArray.get!_set!_same, writeLE_get!_outside, UInt8.ofNat_toNat] <;> rfl
  case res =>
    intro k hk
    simp (disch := wdisch) only [ByteArray.get!_set!_ne, writeLE_get!_outside]
    by_cases hk8 : k < 8
    · rw [copy_byte (by omega) (by omega) (by simp only [writeLE_size]; omega)]
      congr 1; omega
    · rw [writeLE_get!_outside (by omega), copy_byte (by omega) (by omega) (by omega)]
      congr 1; omega
  case fp =>
    simp (disch := wdisch) only [ByteArray.get!_set!_ne, writeLE_get!_outside]
    rw [writeLE_get!_inside (k := 0) (by omega) (by simp; omega)]; rfl
  case ba =>
    simp (disch := wdisch) only [ByteArray.get!_set!_ne, writeLE_get!_outside]
    rw [show SP - 48 + 46 = SP - 48 + 45 + 1 by omega,
      writeLE_get!_inside (by omega) (by simp; omega)]; rfl
  case us =>
    have hds := fun i (h : i < 10) => hd i h
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ] at *
    simp (disch := wdisch) only [ByteArray.get!_set!_ne, writeLE_get!_outside]
    rw [ByteArray.get!_set!_same _ _ _ (by simp; omega)]
    have := hds 0 (by omega); have := hds 1 (by omega); have := hds 2 (by omega)
    have := hds 3 (by omega); have := hds 4 (by omega); have := hds 5 (by omega)
    have := hds 6 (by omega); have := hds 7 (by omega); have := hds 8 (by omega)
    have := hds 9 (by omega)
    simp only [UInt8.toNat_ofNat', BitVec.toNat_sub, toNat_ofNat32, Nat.zero_add, Nat.add_zero,
      Nat.reduceAdd, Nat.reducePow] at *
    omega
  case hash =>
    rw [readLE_writeLE_four (by simp; omega)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add,
      Nat.add_zero, Nat.reduceAdd, Nat.reducePow, Nat.pow_zero, Nat.mul_one]
    omega

end Wasm.SolveSim
