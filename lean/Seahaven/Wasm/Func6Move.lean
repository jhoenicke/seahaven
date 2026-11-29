import Seahaven.Wasm.Func6Movable

/-!
# Func 6: the front half of `move`

* `copy_sim`: `pCopy` builds the child struct at `F` as a byte copy of the one at `P`
  (`copyMem`, `PosAt.copy`);
* `destupd_sim`: `pDestUpd` is `moveDestPre` (flute onto a pile, a king pile, or the cells);
* `remove_sim`: `pRemove` + `call 2` + `pAfter2` is `removeFlute` (`removeFlutePre`, then the
  cleanup through func 2, `MidSim.cleanup_call`); `busyAces` is left on the stack for the drain.
-/

namespace Wasm.Func6Move

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry Func6KS Func6Prologue Func6Comp
  Func6PileCode Func6Dest Func6Movable

theorem copy_byte (m m' : ByteArray) (a b n k : Nat) (hk : k < n) (hm : a + n ≤ m.size) :
    (writeLE m a n (readLE m' b n)).get! (a + k) = m'.get! (b + k) := by
  rw [writeLE_get!_inside hk hm]
  apply UInt8.toNat_inj.1
  have h2 : 2 ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
  rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, h2]
  exact readLE_byte m' b n k hk

/-- The five writes of `pCopy`. -/
def copyMem (M : ByteArray) (P F : Nat) : ByteArray :=
  writeLE (writeLE (writeLE (writeLE (writeLE M (F + 32) 4 (readLE M (P + 32) 4)) (F + 24) 8
    (readLE M (P + 24) 8)) (F + 16) 8 (readLE M (P + 16) 8)) (F + 8) 8 (readLE M (P + 8) 8)) F 8 (readLE M P 8)

theorem copyMem_size (M : ByteArray) (P F : Nat) : (copyMem M P F).size = M.size := by
  simp [copyMem]

theorem copyMem_in (M : ByteArray) (P F : Nat) (hF : F + 36 ≤ M.size) (k : Nat) (hk : k < 36) :
    (copyMem M P F).get! (F + k) = M.get! (P + k) := by
  unfold copyMem
  by_cases h0 : k < 8
  · exact copy_byte _ _ _ _ _ _ h0 (by simp; omega)
  rw [writeLE_get!_outside (by omega)]
  by_cases h1 : k < 16
  · rw [show F + k = F + 8 + (k - 8) by omega, copy_byte _ _ _ _ _ _ (by omega) (by simp; omega)]
    congr 1; omega
  rw [writeLE_get!_outside (by omega)]
  by_cases h2 : k < 24
  · rw [show F + k = F + 16 + (k - 16) by omega, copy_byte _ _ _ _ _ _ (by omega) (by simp; omega)]
    congr 1; omega
  rw [writeLE_get!_outside (by omega)]
  by_cases h3 : k < 32
  · rw [show F + k = F + 24 + (k - 24) by omega, copy_byte _ _ _ _ _ _ (by omega) (by simp; omega)]
    congr 1; omega
  rw [writeLE_get!_outside (by omega)]
  rw [show F + k = F + 32 + (k - 32) by omega, copy_byte _ _ _ _ _ _ (by omega) (by omega)]
  congr 1; omega

theorem copyMem_out (M : ByteArray) (P F a : Nat) (ha : a < F ∨ F + 36 ≤ a) :
    (copyMem M P F).get! a = M.get! a := by
  unfold copyMem
  rw [writeLE_get!_outside (by omega), writeLE_get!_outside (by omega), writeLE_get!_outside (by omega),
    writeLE_get!_outside (by omega), writeLE_get!_outside (by omega)]

/-- After `pCopy`: the 36 struct bytes at `F` are those at `P`. -/
theorem copy_sim {σ} (env : Env σ) (st : Store σ) (P F pile : Nat) (ls : List Val)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl12 : ls[12]? = some (.i32 (BitVec.ofNat 32 pile)))
    (hl20 : ls[20]? = some (.i32 (BitVec.ofNat 32 (F + 14))))
    (hpile : pile < 10) (hFP : F + 48 ≤ P) (hF0 : 2099400 ≤ F)
    (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) :
    ∃ M1 : ByteArray, Runs env pCopy ⟨st, ls, []⟩
        (.normal, ⟨{ st with mem := M1 }, ls.set 3 (.i32 (BitVec.ofNat 32 (st.mem.get! (P + 14 + pile)).toNat)), []⟩) ∧
      M1.size = st.mem.size ∧ (∀ k, k < 36 → M1.get! (F + k) = st.mem.get! (P + k)) ∧
      (∀ a, a < F ∨ F + 36 ≤ a → M1.get! a = st.mem.get! a) := by
  refine ⟨?mem, ?run, ?_, ?_, ?_⟩
  case run =>
    simp only [pCopy]
    kstep [hl2, hlen]
    kstep [hl0, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hl2, hlen]
    kstep [hl0, hlen]
    kstep [hlen]
    kstep [hlen]
    iterate 12 kstep [hl0, hl2, hlen]
    kstep [hl12, hlen]
    kstep [hl20, hlen]
    kstep [hlen]
    rw [show pile + (F + 14) = F + (14 + pile) by omega]
    have hcm := copyMem_in st.mem P F (by omega) (14 + pile) (by omega)
    simp only [copyMem] at hcm
    kstep [hlen, hcm]
    kstep [hlen]
    rw [show P + (14 + pile) = P + 14 + pile by omega]
    exact Runs.nil _
  · exact copyMem_size st.mem P F
  · exact copyMem_in st.mem P F (by omega)
  · exact copyMem_out st.mem P F

theorem readLE_go_shift (m m' : ByteArray) (a b : Nat) :
    ∀ n acc, (∀ k, k < n → m.get! (a + k) = m'.get! (b + k)) →
      readLE.go m a n acc = readLE.go m' b n acc := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro acc h
    simp only [readLE.go]
    rw [h n (by omega)]
    exact ih _ (fun k hk => h k (by omega))

theorem readLE_shift {m m' : ByteArray} {a b n : Nat}
    (h : ∀ k, k < n → m.get! (a + k) = m'.get! (b + k)) : readLE m a n = readLE m' b n :=
  readLE_go_shift m m' a b n 0 h

/-- A struct copied byte for byte holds the same position. -/
theorem PosAt.copy {M M' : ByteArray} {P F : Nat} {G : PosType} (h : PosAt M P G)
    (hc : ∀ k, k < 36 → M'.get! (F + k) = M.get! (P + k)) : PosAt M' F G where
  hash := by
    show readLE M' F 4 = _
    rw [readLE_shift (b := P) (fun k hk => hc k (by omega))]; exact h.hash
  pileDepth i hi := by
    show readLE M' (F + 4 + i) 1 = _
    rw [readLE_one, show F + 4 + i = F + (4 + i) by omega, hc _ (by omega), ← readLE_one,
      show P + (4 + i) = P + 4 + i by omega]; exact h.pileDepth i hi
  pileFlute i hi := by
    show readLE M' (F + 14 + i) 1 = _
    rw [readLE_one, show F + 14 + i = F + (14 + i) by omega, hc _ (by omega), ← readLE_one,
      show P + (14 + i) = P + 14 + i by omega]; exact h.pileFlute i hi
  aces i hi := by
    show readLE M' (F + 24 + i) 1 = _
    rw [readLE_one, show F + 24 + i = F + (24 + i) by omega, hc _ (by omega), ← readLE_one,
      show P + (24 + i) = P + 24 + i by omega]; exact h.aces i hi
  kings i hi := by
    show readLE M' (F + 28 + i) 1 = _
    rw [readLE_one, show F + 28 + i = F + (28 + i) by omega, hc _ (by omega), ← readLE_one,
      show P + (28 + i) = P + 28 + i by omega]; exact h.kings i hi
  usedSpace := by
    show readLE M' (F + 32) 1 = _
    rw [readLE_one, hc 32 (by omega), ← readLE_one]; exact h.usedSpace
  freePiles := by
    show readLE M' (F + 33) 1 = _
    rw [readLE_one, hc 33 (by omega), ← readLE_one]; exact h.freePiles
  busyAces := by
    show readLE M' (F + 34) 1 = _
    rw [readLE_one, hc 34 (by omega), ← readLE_one]; exact h.busyAces

theorem destupd_sim {σ} (env : Env σ) (st : Store σ) (F : Nat) (pu : UInt32) (tp : UInt8) (q : PosType)
    (ls : List Val) (hp : pu.toNat < 10) (htp : tp.toNat ≤ 14)
    (hlen : ls.length = 35) (hl1 : ls[1]? = some (.i32 (BitVec.ofNat 32 tp.toNat)))
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl3 : ls[3]? = some (.i32 (BitVec.ofNat 32 (q.pileFlute.get ⟨pu.toNat, hp⟩).toNat)))
    (hl20 : ls[20]? = some (.i32 (BitVec.ofNat 32 (F + 14))))
    (hl33 : ls[33]? = some (.i32 (BitVec.ofNat 32 (F + 18))))
    (hpos : PosAt st.mem F q) (hF : F + 48 ≤ st.mem.size) (hF0 : 2099400 ≤ F) (hsz : st.mem.size < 2 ^ 32) :
    ∃ (M1 : ByteArray) (ls1 : List Val), Runs env [.block .empty pDestUpd] ⟨st, ls, []⟩
        (.normal, ⟨{ st with mem := M1 }, ls1, []⟩) ∧
      M1.size = st.mem.size ∧ PosAt M1 F (SolverSpec.moveDestPre pu tp hp q) ∧
      (∀ a, a < F ∨ F + 36 ≤ a → M1.get! a = st.mem.get! a) ∧
      ls1.length = 35 ∧ (∀ k, k ≠ 4 → ls1[k]? = ls[k]?) := by
  have hfl := hpos.pileFlute pu.toNat hp
  simp only [u8, readLE_one] at hfl
  have u8add : ∀ a b : UInt8, UInt8.ofNat (a.toNat + b.toNat) = a + b := fun a b => by
    apply UInt8.toNat_inj.1; simp [UInt8.toNat_add]
  have u8sub : ∀ a b : UInt8, UInt8.ofNat (BitVec.ofNat 32 a.toNat - BitVec.ofNat 32 b.toNat).toNat = a - b :=
    fun a b => by
      apply UInt8.toNat_inj.1
      have := a.toNat_lt; have := b.toNat_lt
      simp [UInt8.toNat_sub, BitVec.toNat_sub]
      omega
  by_cases h9 : tp.toNat ≤ 9
  · have hpf := hpos.pileFlute tp.toNat (by omega)
    simp only [u8, readLE_one] at hpf
    refine ⟨?mem, ?locs, ?run, ?_, ?_, ?_, ?_, ?_⟩
    case run =>
      apply Runs.block_head (np := 0) (nr := 0) (by rfl) (sig := .br 0)
      · simp only [pDestUpd]
        kstep [hl1, hlen]
        kstep [hlen]
        kstep [hlen, show (9#32 : BitVec 32) = BitVec.ofNat 32 9 from rfl, ule_ofNat tp.toNat 9 (by omega) (by omega)]
        apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl) (by simp [h9]) (by decide)
          (sig := .br 1)
        · kstep [hl1, hlen]
          kstep [hl20, hlen]
          kstep [hlen]
          kstep [hlen]
          kstep [hlen]
          kstep [hlen]
          kstep [hl3, hlen]
          kstep [hlen]
          kstep [hlen]
          exact Runs.br_head _
        · rfl
      · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
        exact Runs.nil _
    · simp
    · have e1 : st.mem.get! (tp.toNat + (F + 14)) = q.pileFlute[tp.toNat] :=
        UInt8.toNat_inj.1 (by rw [show tp.toNat + (F + 14) = F + 14 + tp.toNat by omega, hpf])
      rw [e1, UInt8.ofNat_toNat, show tp.toNat + (F + 14) = F + 14 + tp.toNat by omega]
      simp only [SolverSpec.moveDestPre, dif_pos (show tp.toNat < 10 by omega)]
      exact DrainStep.PosAt.set_pileFlute hpos (by omega) _ (by omega)
    · intro a ha
      exact ByteArray.get!_set!_ne _ _ _ _ (by omega)
    · simp [hlen]
    · intro k hk
      simp [List.getElem?_set, Ne.symm hk]
  · have hus := hpos.usedSpace
    simp only [u8, readLE_one] at hus
    have e3 : st.mem.get! (F + 32) = q.usedSpace := UInt8.toNat_inj.1 hus
    by_cases h13 : tp.toNat ≤ 13
    · have hkg := hpos.kings (tp.toNat - 10) (by omega)
      simp only [u8, readLE_one] at hkg
      have e2 : st.mem.get! (tp.toNat + (F + 18)) = q.kings[tp.toNat - 10] :=
        UInt8.toNat_inj.1 (by rw [show tp.toNat + (F + 18) = F + 28 + (tp.toNat - 10) by omega, hkg])
      refine ⟨?mem2, ?locs2, ?run2, ?_, ?_, ?_, ?_, ?_⟩
      case run2 =>
        apply Runs.block_head (np := 0) (nr := 0) (by rfl) (sig := .normal)
        · simp only [pDestUpd]
          kstep [hl1, hlen]
          kstep [hlen]
          kstep [hlen, show (9#32 : BitVec 32) = BitVec.ofNat 32 9 from rfl, ule_ofNat tp.toNat 9 (by omega) (by omega)]
          apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp; omega) (Runs.nil _)
          simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
          kstep [hl1, hlen]
          kstep [hlen]
          kstep [hlen, show (13#32 : BitVec 32) = BitVec.ofNat 32 13 from rfl, ule_ofNat tp.toNat 13 (by omega) (by omega)]
          apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl) (by simp [h13]) (by decide)
          · kstep [hl1, hlen]
            kstep [hl33, hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hlen]
            kstep [hl3, hlen]
            kstep [hlen]
            kstep [hlen]
            exact Runs.nil _
          · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
            kstep [hl2, hlen]
            kstep [hl2, hlen]
            kstep [hlen]
            kstep [hl3, hlen]
            kstep [hlen]
            kstep [hlen]
            exact Runs.nil _
        · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil, List.nil_append]
          exact Runs.nil _
      · simp
      · rw [e2, e3, UInt8.ofNat_toNat, show tp.toNat + (F + 18) = F + 28 + (tp.toNat - 10) by omega]
        simp only [SolverSpec.moveDestPre, dif_neg (show ¬ tp.toNat < 10 by omega),
          dif_pos (show tp.toNat < 14 by omega)]
        exact DrainStep.PosAt.set_usedSpace (DrainStep.PosAt.set_kings hpos (by omega) _ (by omega)) _
          (by simp; omega)
      · intro a ha
        rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), ByteArray.get!_set!_ne _ _ _ _ (by omega)]
      · simp [hlen]
      · intro k hk
        simp [Ne.symm hk]
    · -- the extra cells
      refine ⟨?mem3, ?locs3, ?run3, ?_, ?_, ?_, ?_, ?_⟩
      case run3 =>
        apply Runs.block_head (np := 0) (nr := 0) (by rfl) (sig := .normal)
        · simp only [pDestUpd]
          kstep [hl1, hlen]
          kstep [hlen]
          kstep [hlen, show (9#32 : BitVec 32) = BitVec.ofNat 32 9 from rfl, ule_ofNat tp.toNat 9 (by omega) (by omega)]
          apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp; omega) (Runs.nil _)
          simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
          kstep [hl1, hlen]
          kstep [hlen]
          kstep [hlen, show (13#32 : BitVec 32) = BitVec.ofNat 32 13 from rfl, ule_ofNat tp.toNat 13 (by omega) (by omega)]
          apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp; omega) (Runs.nil _)
          simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
          kstep [hl2, hlen]
          kstep [hl2, hlen]
          kstep [hlen]
          kstep [hl3, hlen]
          kstep [hlen]
          kstep [hlen]
          exact Runs.nil _
        · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil, List.nil_append]
          exact Runs.nil _
      · simp
      · rw [e3, UInt8.ofNat_toNat]
        simp only [SolverSpec.moveDestPre, dif_neg (show ¬ tp.toNat < 10 by omega),
          dif_neg (show ¬ tp.toNat < 14 by omega)]
        exact DrainStep.PosAt.set_usedSpace hpos _ (by omega)
      · intro a ha
        rw [ByteArray.get!_set!_ne _ _ _ _ (by omega)]
      · exact hlen
      · intros; rfl

theorem remove_sim {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun : env.module.funcs[0]? = some SolverCode.func2)
    (hty : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (st : Store σ) (g : Globals) (F : Nat) (pu : UInt32) (q : PosType) (ls : List Val)
    (hp : pu.toNat < 10) (hd1 : 1 ≤ (q.pileDepth.get ⟨pu.toNat, hp⟩).toNat)
    (hd5 : (q.pileDepth.get ⟨pu.toNat, hp⟩).toNat ≤ 5)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64)
    (hlay : LayoutAt st.mem g) (htab : TablesAt st.mem) (hpos : PosAt st.mem F q)
    (hlen : ls.length = 35) (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hl12 : ls[12]? = some (.i32 (BitVec.ofNat 32 pu.toNat)))
    (hl17 : ls[17]? = some (.i32 (BitVec.ofNat 32 (F + 4))))
    (hF : F + 48 ≤ st.mem.size) (hF0 : 2099400 ≤ F) (hsz : st.mem.size < 2 ^ 32) :
    ∃ (fk : UInt16) (p1 : PosType) (M1 : ByteArray),
      (removeFlute pu).run (g, q) = .ok fk (g, p1) ∧
      Runs env (pRemove ++ [.call 2] ++ pAfter2) ⟨st, ls, []⟩
        (.normal, ⟨{ st with mem := M1 }, ((ls.set 4 (.i32 (BitVec.ofNat 32 (F + 4 + pu.toNat)))).set 21
          (.i32 (BitVec.ofNat 32 fk.toNat))).set 1 (.i32 (BitVec.ofNat 32 p1.busyAces.toNat)),
          [.i32 (BitVec.ofNat 32 p1.busyAces.toNat)]⟩) ∧
      PosAt M1 F p1 ∧ M1.size = st.mem.size ∧ (∀ a, a < F ∨ F + 36 ≤ a → M1.get! a = st.mem.get! a) := by
  -- the decrement and the hash update give `removeFlutePre`
  have hdep := hpos.pileDepth pu.toNat hp
  simp only [u8, readLE_one] at hdep
  have hph := htab.pileHashes pu.toNat hp
  simp only [u32, pileHashesAddr] at hph
  have hh := hpos.hash
  simp only [u32] at hh
  have hmod : (pu.toNat * 4 + 1296) % 4294967296 = pu.toNat * 4 + 1296 := by omega
  -- the memory after the two writes
  generalize hM' : writeLE (st.mem.set! (F + 4 + pu.toNat) (q.pileDepth.get ⟨pu.toNat, hp⟩ - 1)) F 4
    (q.hash - pileHashes[pu.toNat]'hp).toNat = M' at *
  have R1 : Runs env pRemove ⟨st, ls, []⟩ (.normal, ⟨{ st with mem := M' },
      ls.set 4 (.i32 (BitVec.ofNat 32 (F + 4 + pu.toNat))),
      [.i32 (BitVec.ofNat 32 F), .i32 (BitVec.ofNat 32 pu.toNat)]⟩) := by
    simp only [pRemove]
    kstep [hl12, hlen]
    kstep [hl17, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    rw [show pu.toNat + (F + 4) = F + 4 + pu.toNat by omega]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hl2, hlen]
    kstep [hl2, hlen]
    kstep [hlen]
    kstep [hl12, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    have e1 : st.mem.get! (F + 4 + pu.toNat) - UInt8.ofNat 1 = q.pileDepth.get ⟨pu.toNat, hp⟩ - 1 := by
      rw [show st.mem.get! (F + 4 + pu.toNat) = q.pileDepth.get ⟨pu.toNat, hp⟩ from
        UInt8.toNat_inj.1 (by rw [hdep]; rfl)]
      rfl
    have e2 : (BitVec.ofNat 32 (readLE st.mem F 4) - BitVec.ofNat 32 (readLE st.mem (pu.toNat * 4 + 1296) 4)).toNat =
        (q.hash - pileHashes[pu.toNat]'hp).toNat := by
      rw [hh, show pu.toNat * 4 + 1296 = 1296 + 4 * pu.toNat by omega, hph]
      simp [UInt32.toNat_sub, BitVec.toNat_sub]
    rw [e1, e2, hM']
    kstep [hl12, hlen]
    kstep [hl2, hlen]
    exact Runs.nil _
  have hM's : M'.size = st.mem.size := by rw [← hM']; simp
  have hM'f : ∀ a, a < F ∨ F + 36 ≤ a → M'.get! a = st.mem.get! a := fun a ha => by
    rw [← hM', writeLE_get!_outside (by omega), ByteArray.get!_set!_ne _ _ _ _ (by omega)]
  have hpos' : PosAt M' F (removeFlutePre pu hp q) := by
    rw [← hM']
    exact DrainLoop.PosAt.set_hash (DrainStep.PosAt.set_pileDepth hpos hp _ (by omega)) _ (by simp; omega)
  have hlay' : LayoutAt M' g := MidSim.LayoutAt.congr hlay hM's (fun a ha => hM'f a (Or.inl (by omega)))
  have htab' : TablesAt M' := MidSim.TablesAt.congr htab (fun a ha => hM'f a (Or.inl (by omega)))
  have hd5' : ((removeFlutePre pu hp q).pileDepth[pu.toNat]'hp).toNat ≤ 5 := by
    show ((q.pileDepth.set pu.toNat (q.pileDepth[pu.toNat]'hp - 1) hp)[pu.toNat]'hp).toNat ≤ 5
    rw [Vector.getElem_set_self, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; exact hd1)]
    have : (q.pileDepth[pu.toNat]'hp).toNat ≤ 5 := hd5
    show _ - 1 ≤ 5; omega
  obtain ⟨fk, p1, mem', hcl, hcall, hpos1, hs1, hf1⟩ := MidSim.cleanup_call env himp hfun hty
    { st with mem := M' } g (removeFlutePre pu hp q) F pu.toNat hlay' htab' hpos' (by omega)
    (by simp only; omega) (by simp only; omega) hp hpiles hreal hd5'
  rw [UInt32.ofNat_toNat] at hcl
  have hs1' : mem'.size = st.mem.size := by simp only at hs1; omega
  have hbusy := hpos1.busyAces
  simp only [u8, readLE_one] at hbusy
  refine ⟨fk, p1, mem', ?_, ?_, hpos1, by simp only at hs1; omega, fun a ha => by
    simp only at hf1; rw [hf1 a ha, hM'f a ha]⟩
  · rw [removeFlute_eq pu g q hp]; exact hcl
  · rw [List.append_assoc]
    refine Runs.append R1 (Runs.cons (RunsI.call (MidSim.funcType2 env himp hfun hty) hcall) ?_)
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons, List.drop_zero, pAfter2]
    kstep [hlen]
    kstep [hl2, hlen]
    kstep [hlen, hbusy]
    kstep [hlen]
    exact Runs.nil _

end Wasm.Func6Move
