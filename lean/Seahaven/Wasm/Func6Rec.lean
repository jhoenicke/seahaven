import Seahaven.Wasm.Func6DrainSpec
import Seahaven.Wasm.ResSim

/-!
# Func 6: the recursive call and the update of `solvable`

`pRec` reads the child's closure info, `call 6` recurses on the child struct at `F` (its result
supplied by the caller as a `Calls` fact, from the contract at the smaller depth bound), and
`pCombine` folds the child's answer into `solvable` through `subsetTable` and the component bits;
`solNext` is the value, as the code computes it.  The iteration leaves with `br 1` when
`solvable` reaches `allkings`, with `br 0` otherwise.
-/

namespace Wasm.Func6Rec

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry Func6KS Func6Prologue Func6Comp
  Func6PileCode Func6Dest Func6Movable Func6Move Func6DrainSpec

/-- The new `solvable` after one move, as the code computes it. -/
def solNext (sol comp mv fk cs sh off sv : Nat) : Nat :=
  let cs' := cs &&& (fk >>> sh)
  let mv' := mv &&& ((subsetTable.toArray.getD (off + cs') 0).toNat >>> sv)
  sol ||| (if mv' &&& comp = 0 then 0 else comp) ||| mv'

theorem rec_sim {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (st : Store σ) (M M2 : ByteArray) (F fp sol comp mv fk cs sv allk : Nat) (c : PosType) (ls : List Val)
    (hfp : c.freePiles.toNat = fp) (hfp11 : fp < 11)
    (hsol : sol < 65536) (hcomp : comp < 256) (hmv : mv < 256) (hfk : fk < 65536) (hcs : cs < 65536)
    (hsv : sv < 16) (hallk : allk < 256)
    (hidx : (closureInfos[fp]).offset.toNat + (cs &&& (fk >>> (closureInfos[fp]).shiftValue.toNat)) < 100)
    (hlen : ls.length = 35) (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl9 : ls[9]? = some (.i32 (BitVec.ofNat 32 sol))) (hl15 : ls[15]? = some (.i32 (BitVec.ofNat 32 allk)))
    (hl16 : ls[16]? = some (.i32 (BitVec.ofNat 32 comp))) (hl21 : ls[21]? = some (.i32 (BitVec.ofNat 32 fk)))
    (hl26 : ls[26]? = some (.i32 (BitVec.ofNat 32 sv))) (hl34 : ls[34]? = some (.i32 (BitVec.ofNat 32 mv)))
    (hpos : PosAt M F c) (htab : TablesAt M) (hF : F + 48 ≤ M.size) (hF0 : 2099400 ≤ F)
    (hsz : M.size < 2 ^ 32) (htab2 : TablesAt M2) (hF2 : F + 48 ≤ M2.size) (hsz2 : M2.size < 2 ^ 32)
    (hcall : Calls env 6 [.i32 (BitVec.ofNat 32 F)] { st with mem := M }
      ([.i32 (BitVec.ofNat 32 cs)], { st with mem := M2 })) :
    ∃ ls' : List Val,
      Runs env (pRec ++ [.call 6] ++ pCombine) ⟨{ st with mem := M }, ls, []⟩
        (if solNext sol comp mv fk cs (closureInfos[fp]).shiftValue.toNat (closureInfos[fp]).offset.toNat sv
            = allk then .br 1 else .br 0, ⟨{ st with mem := M2 }, ls', []⟩) ∧
      ls'.length = 35 ∧ (∀ k, k ≠ 4 → k ≠ 9 → ls'[k]? = ls[k]?) ∧
      ls'[9]? = some (.i32 (BitVec.ofNat 32
        (solNext sol comp mv fk cs (closureInfos[fp]).shiftValue.toNat (closureInfos[fp]).offset.toNat sv))) := by
  have hci := htab.closureInfos fp hfp11
  simp only [u8, readLE_one, closureInfosAddr] at hci
  have hci2 := htab2.closureInfos fp hfp11
  simp only [u8, readLE_one, closureInfosAddr] at hci2
  have hfpm := hpos.freePiles
  simp only [u8, readLE_one, hfp] at hfpm
  have hsh16 : (closureInfos[fp]).shiftValue.toNat < 16 := by
    have hh : ∀ f : Fin 11, (closureInfos.get f).shiftValue.toNat < 16 := by decide
    simpa [Vector.get] using hh ⟨fp, hfp11⟩
  have hoff100 : (closureInfos[fp]).offset.toNat < 100 := by
    have hh : ∀ f : Fin 11, (closureInfos.get f).offset.toNat < 100 := by decide
    simpa [Vector.get] using hh ⟨fp, hfp11⟩
  generalize (closureInfos[fp]).shiftValue.toNat = sh at hci hci2 hidx hsh16 ⊢
  generalize (closureInfos[fp]).offset.toNat = off at hci hci2 hidx hoff100 ⊢
  obtain ⟨hsh, -, -⟩ := hci
  obtain ⟨-, -, hoff⟩ := hci2
  have hmod : (fp * 3 + 1040) % 4294967296 = fp * 3 + 1040 := by omega
  have hmod3 : (fp * 3) % 4294967296 = fp * 3 := by omega
  have hsh' : (M.get! (fp * 3 + 1040)).toNat = sh := by
    rw [show fp * 3 + 1040 = 1040 + 3 * fp by omega]; exact hsh
  have hoff' : (M2.get! (fp * 3 + 1042)).toNat = off := by
    rw [show fp * 3 + 1042 = 1040 + 3 * fp + 2 by omega]; exact hoff
  rw [Nat.shiftRight_eq_div_pow, Nat.land_comm] at hidx
  refine ⟨?locs, ?run, ?_, ?_, ?_⟩
  case run =>
    simp only [pRec, List.cons_append, List.nil_append, List.append_assoc]
    kstep [hl9, hlen]
    kstep [hl16, hlen]
    kstep [hlen]
    kstep [hl34, hlen]
    kstep [hl21, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hl2, hlen]
    kstep [hlen, hfpm]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen, hsh']
    kstep [hlen]
    kstep [hl2, hlen]
    refine Runs.cons (RunsI.call (ResSim.funcType6 env himp hfun6 hty0) hcall) ?_
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons, List.drop_zero, pCombine]
    have hfs : fk / 2 ^ sh < 65536 := lt_of_le_of_lt (Nat.div_le_self _ _) hfk
    have hand : fk / 2 ^ sh &&& cs < 65536 := lt_of_le_of_lt Nat.and_le_right hcs
    have hst := htab2.subsetTable (off + (fk / 2 ^ sh &&& cs)) hidx
    simp only [u16, subsetTableAddr] at hst
    rw [show 1088 + 2 * (off + (fk / 2 ^ sh &&& cs)) = (fk / 2 ^ sh &&& cs) * 2 + off * 2 + 1088 by omega] at hst
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen, hoff']
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen, hst]
    have hstl := (subsetTable[off + (fk / 2 ^ sh &&& cs)]'hidx).toNat_lt
    have hsd : subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv < 65536 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hstl
    have hmv' : mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv < 256 :=
      lt_of_le_of_lt Nat.and_le_left hmv
    have hmc : mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv &&& comp < 256 :=
      lt_of_le_of_lt Nat.and_le_right hcomp
    kstep [hl26, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hl16, hlen]
    kstep [hlen]
    kstep [hlen]
    have hsn : solNext sol comp mv fk cs sh off sv =
        sol ||| (if (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) &&& comp = 0 then 0
          else comp) ||| (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) := by
      simp only [solNext, Nat.shiftRight_eq_div_pow, Nat.land_comm cs, Array.getD, Vector.size_toArray,
        dif_pos hidx]
      rfl
    rw [hsn]
    have hsel : (if BitVec.ofNat 32 ((mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) &&& comp) = 0 then Val.i32 0#32 else Val.i32 (BitVec.ofNat 32 comp)) =
        Val.i32 (BitVec.ofNat 32 (if (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) &&& comp = 0 then 0 else comp)) := by
      by_cases h0 : (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) &&& comp = 0
      · simp [h0]
      · rw [if_neg (fun h => ofNat32_ne (b := 0) (by omega) (by decide) h0 (by rw [h]; rfl)), if_neg h0]
    rw [hsel]
    have hselb : (if (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) &&& comp = 0 then 0 else comp) < 256 := by split <;> omega
    have hor1 : sol ||| (if (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) &&& comp = 0 then 0 else comp) < 65536 :=
      Nat.or_lt_two_pow (n := 16) hsol (by omega)
    have hor2 : sol ||| (if (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) &&& comp = 0 then 0 else comp) ||| (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) < 65536 :=
      Nat.or_lt_two_pow (n := 16) hor1 (by omega)
    have hl4' : ((ls.set 4 (Val.i32 (BitVec.ofNat 32 (fp * 3)))).set 4 (Val.i32 (BitVec.ofNat 32 (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv))))[4]? =
        some (.i32 (BitVec.ofNat 32 (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv))) := by simp [hlen]
    kstep [hlen]
    kstep [hlen, hl4']
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen, hl15]
    kstep [hlen]
    by_cases hya : sol ||| (if (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) &&& comp = 0 then 0 else comp) ||| (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) = allk
    · rw [if_pos hya]
      apply Runs.br_if_not (s := []) (by simp [hya])
      kstep [hlen, hl15]
      kstep [hlen]
      rw [← hya, List.set_set]
      exact Runs.br_head _
    · rw [if_neg hya]
      have hne := ofNat32_ne (by omega) (by omega) hya
      exact Runs.br_if_taken (s := []) (v := 1#32) (by simp only [bne_iff_ne, ne_eq, hne]; rfl) (by decide)
  · simp [hlen]
  · intro k h4 h9
    simp [List.getElem?_set, Ne.symm h4, Ne.symm h9]
  · have hsn : solNext sol comp mv fk cs sh off sv =
        sol ||| (if (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) &&& comp = 0 then 0
          else comp) ||| (mv &&& subsetTable[off + (fk / 2 ^ sh &&& cs)].toNat / 2 ^ sv) := by
      simp only [solNext, Nat.shiftRight_eq_div_pow, Nat.land_comm cs, Array.getD, Vector.size_toArray,
        dif_pos hidx]
      rfl
    rw [hsn]; simp [hlen]

end Wasm.Func6Rec
