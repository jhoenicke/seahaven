import Seahaven.Wasm.Func6Dest

/-!
# Func 6: the inlined `getMovable`

`movableVal` is `getMovable`'s value in closed form (`getMovable_eq`); `gmov_sim` runs the
compiled block (`pMovBody`, result in local 34 after `pTest`'s `tee`) against it, reading
`possibleKings` from the frame bytes `F+40…` and `kingOnPileMap` from the tables.
-/

namespace Wasm.Func6Movable

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry Func6KS Func6Prologue Func6Comp
  Func6PileCode Func6Dest

/-- What `getMovable` returns (`1 ≤ fluteLen`, `toPile ≤ 14`). -/
def movableVal (ki : KingInfo) (sv fl tp : Nat) : Nat :=
  if 5 < fl then 0
  else if tp < 10 then (ki.possibleKings.toArray.getD (fl - 1) 0).toNat
  else if tp < 14 then (ki.possibleKings.toArray.getD fl 0).toNat |||
      ((ki.possibleKings.toArray.getD (fl - 1) 0).toNat &&& ((kingOnPileMap.toArray.getD (tp - 10) 0).toNat >>> sv))
  else (ki.possibleKings.toArray.getD fl 0).toNat

theorem getMovable_eq (ki : KingInfo) (sv fl tp : UInt8) (g : Globals) (hfl : 1 ≤ fl.toNat)
    (htp : tp.toNat ≤ 14) (hsv : sv.toNat < 16) :
    ∃ mv : UInt16, getMovable ki sv fl tp g = .ok mv g ∧
      mv.toNat = movableVal ki sv.toNat fl.toNat tp.toNat := by
  unfold getMovable movableVal
  by_cases h5 : 5 < fl.toNat
  · refine ⟨0, ?_, by simp [h5]⟩
    have : fl > 5 := by rw [GT.gt, UInt8.lt_iff_toNat_lt]; exact h5
    simp [this, pure, EStateM.pure]
  · have h5' : ¬ fl > 5 := by rw [GT.gt, UInt8.lt_iff_toNat_lt]; exact h5
    have hi1 : (fl - 1).toUInt32.toNat = fl.toNat - 1 := by
      rw [UInt8.toNat_toUInt32, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; exact hfl)]; rfl
    have hi0 : fl.toUInt32.toNat = fl.toNat := UInt8.toNat_toUInt32 fl
    by_cases h10 : tp.toNat < 10
    · have h10' : tp < 10 := by rw [UInt8.lt_iff_toNat_lt]; exact h10
      simp only [h5', h10', if_false, if_true, Vector.getE, hi1, bind, EStateM.bind, pure, EStateM.pure,
        getElem?_pos ki.possibleKings (fl.toNat - 1) (by omega)]
      refine ⟨_, rfl, ?_⟩
      simp [h5, h10, Array.getD, show fl.toNat - 1 < 6 by omega]
    · have h10' : ¬ tp < 10 := by rw [UInt8.lt_iff_toNat_lt]; exact h10
      by_cases h14 : tp.toNat < 14
      · have h14' : tp < 14 := by rw [UInt8.lt_iff_toNat_lt]; exact h14
        have hk : (tp - 10).toUInt32.toNat = tp.toNat - 10 := by
          rw [UInt8.toNat_toUInt32, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; show 10 ≤ _; omega)]
          rfl
        simp only [h5', h10', h14', if_false, if_true, Vector.getE, hi1, hi0, hk, bind, EStateM.bind, pure,
          EStateM.pure, getElem?_pos ki.possibleKings (fl.toNat - 1) (by omega),
          getElem?_pos ki.possibleKings fl.toNat (by omega), getElem?_pos kingOnPileMap (tp.toNat - 10) (by omega)]
        refine ⟨_, rfl, ?_⟩
        simp only [h5, h10, h14, if_false, if_true, Array.getD, show fl.toNat - 1 < 6 by omega,
          show fl.toNat < 6 by omega, show tp.toNat - 10 < 4 by omega, dite_true, UInt16.toNat_or,
          UInt16.toNat_and, UInt16.toNat_shiftRight, UInt8.toNat_toUInt16]
        simp only [Vector.size_toArray, show fl.toNat < 6 by omega, show fl.toNat - 1 < 6 by omega,
          show tp.toNat - 10 < 4 by omega, dite_true, Nat.mod_eq_of_lt hsv]
        rfl
      · have h14' : ¬ tp < 14 := by rw [UInt8.lt_iff_toNat_lt]; exact h14
        simp only [h5', h10', h14', if_false, Vector.getE, hi0, bind, EStateM.bind, pure, EStateM.pure,
          getElem?_pos ki.possibleKings fl.toNat (by omega)]
        refine ⟨_, rfl, ?_⟩
        simp [h5, h10, h14, Array.getD, show fl.toNat < 6 by omega]

theorem ult_ofNat (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a).ult (BitVec.ofNat 32 b) = decide (a < b) := by
  simp [BitVec.ult]; omega

theorem ule_ofNat (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a).ule (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  simp [BitVec.ule]; omega

theorem gmov_sim {σ} (env : Env σ) (st : Store σ) (F : Nat) (ki : KingInfo) (sv fl tp : Nat) (ls : List Val)
    (hfl : 1 ≤ fl) (hfl8 : fl < 256) (htp : tp ≤ 14) (hsv : sv < 16)
    (hlen : ls.length = 35) (hl1 : ls[1]? = some (.i32 (BitVec.ofNat 32 tp)))
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F))) (hl5 : ls[5]? = some (.i32 (BitVec.ofNat 32 fl)))
    (hl26 : ls[26]? = some (.i32 (BitVec.ofNat 32 sv)))
    (hki : ∀ c, c < 6 → st.mem.get! (F + 40 + c) = ki.possibleKings.toArray.getD c 0)
    (htab : TablesAt st.mem) (hF : F + 48 ≤ st.mem.size) (hF0 : 2100000 ≤ F) (hsz : st.mem.size < 2 ^ 32) :
    ∃ ls' : List Val, Runs env [.block (.val .i32) pMovBody] ⟨st, ls, []⟩
        (.normal, ⟨st, ls', [.i32 (BitVec.ofNat 32 (movableVal ki sv fl tp))]⟩) ∧
      ls'.length = 35 ∧ (∀ k, k ≠ 4 → ls'[k]? = ls[k]?) := by
  by_cases h5 : 5 < fl
  · refine ⟨ls, ?_, hlen, fun _ _ => rfl⟩
    apply Runs.block_head (np := 0) (nr := 1) (by rfl) (sig := .br 0) (c1 := ⟨st, ls, [.i32 0#32]⟩)
    · simp only [pMovBody]
      kstep [hlen]
      kstep [hl5, hlen]
      kstep [hlen]
      kstep [hlen, show (5#32 : BitVec 32) = BitVec.ofNat 32 5 from rfl, ult_ofNat 5 fl (by omega) (by omega)]
      exact Runs.br_if_taken (s := [.i32 0#32]) (v := 1#32) (by simp [h5]) (by decide)
    · simp only [afterBlock, List.take, List.drop_zero, List.append_nil, movableVal, if_pos h5]
      exact Runs.nil _
  · have hpk1 : st.mem.get! (F + fl + 39) = ki.possibleKings.toArray.getD (fl - 1) 0 := by
      rw [show F + fl + 39 = F + 40 + (fl - 1) by omega]; exact hki _ (by omega)
    have hpk0 : st.mem.get! (F + 40 + fl) = ki.possibleKings.toArray.getD fl 0 := hki _ (by omega)
    have hb1 := (ki.possibleKings.toArray.getD (fl - 1) 0).toNat_lt
    have hb0 := (ki.possibleKings.toArray.getD fl 0).toNat_lt
    -- the common head: `fluteLen ≤ 5`, then drop the default result
    have hhead : ∀ rest r, Runs env rest ⟨st, ls, []⟩ r →
        Runs env ([.i32_const 0, .local_get 5, .i32_const 5, .rel .i32 .gt_u, .br_if 0, .drop] ++ rest)
          ⟨st, ls, []⟩ r := by
      intro rest r h
      simp only [List.cons_append, List.nil_append]
      kstep [hlen]
      kstep [hl5, hlen]
      kstep [hlen]
      kstep [hlen, show (5#32 : BitVec 32) = BitVec.ofNat 32 5 from rfl, ult_ofNat 5 fl (by omega) (by omega)]
      apply Runs.br_if_not (s := [.i32 0#32]) (by simp [h5])
      kstep [hlen]
      exact h
    have hcode : pMovBody = [.i32_const 0, .local_get 5, .i32_const 5, .rel .i32 .gt_u, .br_if 0, .drop] ++
        (pMovBody.drop 6) := rfl
    by_cases h9 : tp ≤ 9
    · refine ⟨ls, ?_, hlen, fun _ _ => rfl⟩
      apply Runs.block_head (np := 0) (nr := 1) (by rfl) (sig := .br 0)
        (c1 := ⟨st, ls, [.i32 (BitVec.ofNat 32 (movableVal ki sv fl tp))]⟩)
      · rw [hcode]
        apply hhead
        simp only [pMovBody, List.drop]
        kstep [hl1, hlen]
        kstep [hlen]
        kstep [hlen, show (9#32 : BitVec 32) = BitVec.ofNat 32 9 from rfl, ule_ofNat tp 9 (by omega) (by omega)]
        apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl) (by simp [h9]) (by decide)
          (sig := .br 1)
        · kstep [hl2, hlen]
          kstep [hl5, hlen]
          kstep [hlen]
          kstep [hlen, hpk1]
          rw [← show movableVal ki sv fl tp = (ki.possibleKings.toArray.getD (fl - 1) 0).toNat by
            simp [movableVal, h5, show tp < 10 by omega]]
          exact Runs.br_head _
        · rfl
      · simp only [afterBlock, List.take, List.drop_zero, List.append_nil]
        exact Runs.nil _
    · have h9' : ¬ BitVec.ofNat 32 tp ≤ BitVec.ofNat 32 9 := by
        rw [BitVec.le_def]; simp; omega
      by_cases h13 : tp ≤ 13
      · -- a king pile: `pk[fl] ||| (pk[fl-1] &&& (kingOnPileMap[tp-10] >>> sv))`
        have hkm := htab.kingOnPileMap (tp - 10) (by omega)
        simp only [u16, kingOnPileMapAddr] at hkm
        rw [show 1336 + 2 * (tp - 10) = tp * 2 + 1316 by omega] at hkm
        have hkmv : kingOnPileMap[tp - 10].toNat = (kingOnPileMap.toArray.getD (tp - 10) 0).toNat := by
          simp [Array.getD, show tp - 10 < 4 by omega]
        have hkml := (kingOnPileMap[tp - 10]'(by omega)).toNat_lt
        refine ⟨ls.set 4 (.i32 (BitVec.ofNat 32 (F + 40 + fl))), ?_, by simp [hlen],
          fun k hk => by simp [List.getElem?_set, Ne.symm hk]⟩
        apply Runs.block_head (np := 0) (nr := 1) (by rfl) (sig := .br 0)
          (c1 := ⟨st, ls.set 4 (.i32 (BitVec.ofNat 32 (F + 40 + fl))),
            [.i32 (BitVec.ofNat 32 (movableVal ki sv fl tp))]⟩)
        · rw [hcode]
          apply hhead
          simp only [pMovBody, List.drop]
          kstep [hl1, hlen]
          kstep [hlen]
          kstep [hlen, show (9#32 : BitVec 32) = BitVec.ofNat 32 9 from rfl, ule_ofNat tp 9 (by omega) (by omega)]
          apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp; omega) (Runs.nil _)
          simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
          kstep [hl1, hlen]
          kstep [hlen]
          kstep [hlen, show (13#32 : BitVec 32) = BitVec.ofNat 32 13 from rfl, ule_ofNat tp 13 (by omega) (by omega)]
          apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl) (by simp [h13]) (by decide)
            (sig := .br 1)
          · kstep [hl2, hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hl5, hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hlen, show F + 40 + fl - 1 = F + fl + 39 by omega, hpk1]
            have hl1' : (ls.set 4 (.i32 (BitVec.ofNat 32 (F + 40 + fl))))[1]? = some (.i32 (BitVec.ofNat 32 tp)) := by
              rw [List.getElem?_set_ne (by decide), hl1]
            kstep [hl1, hl1', hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hlen, hkm]
            kstep [hl26, hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hlen, hpk0]
            kstep [hlen]
            have hv : BitVec.ofNat 32 (ki.possibleKings.toArray.getD (fl - 1) 0).toNat &&&
                BitVec.ofNat 32 (kingOnPileMap[tp - 10].toNat / 2 ^ sv) |||
                BitVec.ofNat 32 (ki.possibleKings.toArray.getD fl 0).toNat =
                BitVec.ofNat 32 (movableVal ki sv fl tp) := by
              have hdiv : kingOnPileMap[tp - 10].toNat / 2 ^ sv < 2 ^ 16 :=
                lt_of_le_of_lt (Nat.div_le_self _ _) hkml
              rw [ofNat_and_ofNat (by omega) (by omega), ofNat_or_ofNat (lt_of_le_of_lt Nat.and_le_left (by omega))
                (by omega)]
              simp only [movableVal, if_neg h5, if_neg (show ¬ tp < 10 by omega), if_pos (show tp < 14 by omega),
                ← hkmv, Nat.shiftRight_eq_div_pow, Nat.lor_comm]
            rw [hv]
            exact Runs.br_head _
          · rfl
        · simp only [afterBlock, List.take, List.drop_zero, List.append_nil]
          exact Runs.nil _
      · -- the extra cells: `pk[fl]`
        refine ⟨ls, ?_, hlen, fun _ _ => rfl⟩
        apply Runs.block_head (np := 0) (nr := 1) (by rfl) (sig := .normal)
          (c1 := ⟨st, ls, [.i32 (BitVec.ofNat 32 (movableVal ki sv fl tp))]⟩)
        · rw [hcode]
          apply hhead
          simp only [pMovBody, List.drop]
          kstep [hl1, hlen]
          kstep [hlen]
          kstep [hlen, show (9#32 : BitVec 32) = BitVec.ofNat 32 9 from rfl, ule_ofNat tp 9 (by omega) (by omega)]
          apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp; omega) (Runs.nil _)
          simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
          kstep [hl1, hlen]
          kstep [hlen]
          kstep [hlen, show (13#32 : BitVec 32) = BitVec.ofNat 32 13 from rfl, ule_ofNat tp 13 (by omega) (by omega)]
          apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp; omega) (Runs.nil _)
          simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
          kstep [hl2, hlen]
          kstep [hlen]
          kstep [hlen]
          kstep [hl5, hlen]
          kstep [hlen]
          kstep [hlen, hpk0]
          rw [← show movableVal ki sv fl tp = (ki.possibleKings.toArray.getD fl 0).toNat by
            simp [movableVal, h5, show ¬ tp < 10 by omega, show ¬ tp < 14 by omega]]
          exact Runs.nil _
        · simp only [afterBlock, List.drop_zero, List.append_nil]
          exact Runs.nil _

end Wasm.Func6Movable
