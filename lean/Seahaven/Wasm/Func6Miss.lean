import Seahaven.Wasm.Func6Loop

/-!
# Func 6: the memo-miss path

`setup_sim` runs `f6setup` (the pile loop's locals); `miss_path_sim` runs everything after a
memo miss — `f6miss`, `computeKingSpaces`, `computeComponentKingBits`, the setup, the pile loop and
`setSlot` — against Lean's loop branch (`recCheck_run_loop_inv`): the result in local 9 is
`recCheckSolvable`'s value and the memo table ends up holding the final `hashmap`.
-/

namespace Wasm.Func6Miss

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry Func6KS Func6Prologue Func6Comp
  Func6PileCode Func6DrainSpec Func6Iter Func6Loop

theorem setup_sim {σ} (env : Env σ) (st : Store σ) (P F : Nat) (ls : List Val)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl2 : ls[2]? = some (.i32 (BitVec.ofNat 32 F)))
    (hP : P + 36 ≤ st.mem.size) (hF : F + 48 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) :
    ∃ ls' : List Val, Runs env f6setup ⟨st, ls, []⟩ (.normal, ⟨st, ls', []⟩) ∧ ls'.length = 35 ∧
      ls'[9]? = some (.i32 0#32) ∧ ls'[15]? = some (.i32 (BitVec.ofNat 32 (st.mem.get! (F + 40)).toNat)) ∧
      ls'[17]? = some (.i32 (BitVec.ofNat 32 (F + 4))) ∧ ls'[20]? = some (.i32 (BitVec.ofNat 32 (F + 14))) ∧
      ls'[27]? = some (.i32 (BitVec.ofNat 32 (P + 4))) ∧ ls'[28]? = some (.i32 (BitVec.ofNat 32 (F + 28))) ∧
      ls'[29]? = some (.i32 (BitVec.ofNat 32 (F + 24))) ∧ ls'[32]? = some (.i32 (BitVec.ofNat 32 (P + 14))) ∧
      ls'[33]? = some (.i32 (BitVec.ofNat 32 (F + 18))) ∧
      (∀ k, k ≠ 9 → k ≠ 15 → k ≠ 17 → k ≠ 20 → k ≠ 27 → k ≠ 28 → k ≠ 29 → k ≠ 32 → k ≠ 33 → ls'[k]? = ls[k]?) := by
  refine ⟨?locs, ?run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case run =>
    simp only [f6setup]
    repeat kstep [hl0, hl2, hlen]
    exact Runs.nil _
  all_goals first
    | (simp [hlen]; done)
    | (simp [Nat.add_comm]; done)
    | (intro k h9 h15 h17 h20 h27 h28 h29 h32 h33
       simp [List.getElem?_set, Ne.symm h9, Ne.symm h15, Ne.symm h17, Ne.symm h20, Ne.symm h27, Ne.symm h28,
         Ne.symm h29, Ne.symm h32, Ne.symm h33])

theorem miss_path_sim {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun2 : env.module.funcs[0]? = some SolverCode.func2)
    (hty2 : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (hdrain : DrainSim6) (m : Nat) (hIH : ContractAt env m)
    (st : Store σ) (g g' : Globals) (p : PosType) (v : UInt16) (P F : Nat)
    (hwf : WellFormedLayout g) (hcan : IsCanonicalPos g p)
    (hreal : ∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g.pos2card[q]'hq)[dd]'hd).toNat < 64)
    (hDS : SolverSpec.DepthSum p ≤ m) (hz : p.hash ≠ 0) (hfree : slotRead g p.hash = UInt8.ofNat FREESLOT)
    (hrun : (recCheckSolvable p).run g = .ok v g')
    (hSPg : st.globals = #[.i32 (BitVec.ofNat 32 F)])
    (hF : 2099400 + 48 * m ≤ F) (hFP : F + 48 ≤ P) (hP : P + 36 ≤ stackTop) (hsz0 : stackTop ≤ st.mem.size)
    (hsz : st.mem.size < 2 ^ 32)
    (hpos : PosAt st.mem P p) (hlay : LayoutAt st.mem g) (htab : TablesAt st.mem) (hhm : HashAt st.mem g.hashmap) :
    ∃ (M' : ByteArray) (ls' : List Val),
      Runs env (f6miss ++ [.loop .empty f6ksBody] ++ f6mid ++ [f6comp] ++ f6setup ++ [.loop .empty f6pileBody] ++ f6slot)
        ⟨st, ((L0 P F).set 1 (.i32 p.hash.toBitVec)).set 4
          (.i32 (BitVec.ofNat 32 (g.hashmap[(slotEntry p.hash).toNat]'(slotEntry_lt p.hash)).toNat)), []⟩
        (.normal, ⟨{ st with mem := M' }, ls', []⟩) ∧
      ls'[2]? = some (.i32 (BitVec.ofNat 32 F)) ∧ ls'[9]? = some (.i32 (BitVec.ofNat 32 v.toNat)) ∧
      M'.size = st.mem.size ∧ HashAt M' g'.hashmap ∧
      ∀ a, ¬ F6Writable (F + 48) (m + 1) a → M'.get! a = st.mem.get! a := by
  unfold stackTop at hP hsz0
  have hfp : p.freePiles.toNat ≤ 10 := by
    have h := freePiles_bound hcan.toSolverInvMerged
    have : p.freePiles.toInt = (p.freePiles.toNat : Int) := rfl
    omega
  -- the Lean side: the prologue's two values, the pile loop, the memo write
  obtain ⟨⟨ki, hki, hkiloc, -⟩, ⟨comp, hcomp⟩⟩ := prologueRuns g p hwf hcan
  obtain ⟨gl, hloop, rfl⟩ := recCheck_run_loop_inv g g' p ki comp v hfp hz hfree hki hcomp hrun
  -- kingSpaces
  obtain ⟨-, M2, L3, R1, hM2s, hM2ki, hM2f, hl3len, hl30, hl32, hl34, hl310, hl311, hl313, hl315, hl319, hl326,
    hl39⟩ := ks_sim env st P F g g p ki _ hwf hcan.toSolverInvBase (by omega) hki hpos htab (by omega) hsz
      (by omega) (by omega) (by omega) (by omega)
  have hfr1 : ∀ j, Wasm.writesL (f6miss ++ [.loop .empty f6ksBody]) j = false →
      L3[j]? = (((L0 P F).set 1 (.i32 p.hash.toBitVec)).set 4
        (.i32 (BitVec.ofNat 32 (g.hashmap[(slotEntry p.hash).toNat]'(slotEntry_lt p.hash)).toNat)))[j]? :=
    fun j hj => (Runs.locals_frame env R1 j hj).1
  have hl312 : L3[12]? = some (.i32 0#32) := by rw [hfr1 12 (by decide)]; simp [L0, z]
  have hl316 : L3[16]? = some (.i32 0#32) := by rw [hfr1 16 (by decide)]; simp [L0, z]
  have hM2f' : ∀ a, (a < missAddr ∨ missAddr + 4 ≤ a) → (a < F + 40 ∨ F + 46 ≤ a) → M2.get! a = st.mem.get! a := hM2f
  have hposM2 : PosAt M2 P p := DrainStep.PosAt.congr hpos (fun a h1 h2 => hM2f' a (Or.inr (by
    simp only [missAddr]; omega)) (Or.inr (by omega)))
  have htabM2 : TablesAt M2 := TablesAt.congr6 htab (fun a ha => hM2f' a (Or.inl (by simp only [missAddr]; omega))
    (Or.inl (by omega)))
  -- the component
  obtain ⟨-, L4, R2, hl4len, hl416, hl4k⟩ := comp_sim env { st with mem := M2 } P g g p comp L3
    hcan.toSolverInvMerged hcomp hposM2 htabM2 (by omega) (by simp only; omega) (by simp only; omega)
    (by simp only; omega) hl3len hl30 hl34 hl39 hl313 hl315 hl316 hl319
  -- the loop's locals
  obtain ⟨L5, R3, hl5len, hl59, hl515, hl517, hl520, hl527, hl528, hl529, hl532, hl533, hl5k⟩ :=
    setup_sim env { st with mem := M2 } P F L4 hl4len
      (by rw [hl4k 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl30])
      (by rw [hl4k 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl32])
      (by simp only; omega) (by simp only; omega) (by simp only; omega)
  -- the pile loop, from pile 0
  have g5 : ∀ k, k ≠ 1 → k ≠ 3 → k ≠ 5 → k ≠ 7 → k ≠ 8 → k ≠ 10 → k ≠ 16 → k ≠ 9 → k ≠ 15 → k ≠ 17 → k ≠ 20 →
      k ≠ 27 → k ≠ 28 → k ≠ 29 → k ≠ 32 → k ≠ 33 → L5[k]? = L3[k]? :=
    fun k h1 h3 h5 h7 h8 h10 h16 h9 h15 h17 h20 h27 h28 h29 h32 h33 => by
      rw [hl5k k h9 h15 h17 h20 h27 h28 h29 h32 h33, hl4k k h1 h3 h5 h7 h8 h10 h16]
  have hkiM2 : ∀ c, c < 6 → M2.get! (F + 40 + c) = ki.possibleKings.toArray.getD c 0 := fun c hc => by
    rw [hM2ki c hc]; simp [Array.getD, Vector.get, hc]
  have hhmM2 : HashAt M2 g.hashmap := HashAt.congr6 hhm (fun a h1 h2 => hM2f' a (Or.inl (by simp only [missAddr]; omega))
    (Or.inl (by omega)))
  have hlayM2 : LayoutAt M2 g := LayoutAt.congr6 hlay hM2s (fun a h1 h2 => hM2f' a (Or.inl (by simp only [missAddr]; omega))
    (Or.inl (by omega)))
  have hk0 : (M2.get! (F + 40)).toNat = ((ki.possibleKings.get 0).toUInt16).toNat := by
    have := hM2ki 0 (by decide); simp only [Nat.add_zero] at this; rw [this]; simp
  rw [hk0] at hl515
  rw [List.range_eq_range'] at hloop
  obtain ⟨M3, L6, R4, ⟨hm3, rfl⟩, hM3s, hhm3, hM3f, hl6len, hl69, hl6fix⟩ := pile_loop env himp hfun2 hty2 hfun6 hty0
    hdrain m hIH { st with mem := M2 } g p ki comp.toUInt16 (ki.possibleKings.get 0).toUInt16 P F hwf hcan hkiloc hreal
    hDS (by simpa using comp.toNat_lt) (by simpa using (ki.possibleKings.get 0).toNat_lt) hSPg hF hFP (by unfold stackTop; omega) (by unfold stackTop; simp only; omega)
    (by simp only; omega) 10 0 0 g M2 L5 v _ (by omega) (by omega) ⟨g.hashmap, rfl⟩ rfl (fun _ _ => rfl) hhmM2
    hposM2 hlayM2 htabM2 hkiM2 hl5len
    (by rw [g5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl30])
    (by rw [g5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl32])
    (by rw [hl59]; rfl)
    (by rw [g5 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl312])
    hl515 (by rw [hl5k 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hl416]; simp)
    hl517 (by rw [g5 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl319])
    hl520 (by rw [g5 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl326])
    hl527 hl528 hl529 hl532 hl533 hloop
  simp only at hM3s hM3f
  have hl60 : L6[0]? = some (.i32 (BitVec.ofNat 32 P)) := by
    rw [hl6fix 0 (by simp [pileFixed]), g5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hl30]
  have hl62 : L6[2]? = some (.i32 (BitVec.ofNat 32 F)) := by
    rw [hl6fix 2 (by simp [pileFixed]), g5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hl32]
  have hM3fix : ∀ a, (a < 1472 ∨ (2098624 ≤ a ∧ a < 2098804) ∨ F + 36 ≤ a) → M3.get! a = M2.get! a :=
    fun a ha => hM3f a (by simp only [F6Writable, hashmapAddr, hitAddr, missAddr, BIG_HASH_SIZE]; omega)
  have hposM3 : PosAt M3 P p := DrainStep.PosAt.congr hposM2 (fun a h1 h2 => hM3fix a (Or.inr (Or.inr (by omega))))
  -- the memo write
  obtain ⟨M4, R5, hM4s, hhm4, hM4f⟩ := slot_sim env { st with mem := M3 } P p { g with hashmap := hm3 } v L6
    hl6len hl60 hl69 hposM3 hhm3 (by simp only; omega) (by simp only; omega) (by simp only; omega)
  simp only at hM4s hM4f
  refine ⟨M4, (L6.set 4 (.i32 p.hash.toBitVec)).set 0 (.i32 (slotHigh p.hash).toBitVec), ?_, by simp [hl62],
    by simp [hl69], by omega, hhm4, fun a ha => ?_⟩
  · rw [show f6miss ++ [.loop .empty f6ksBody] ++ f6mid ++ [f6comp] ++ f6setup ++ [.loop .empty f6pileBody] ++ f6slot =
        (f6miss ++ [.loop .empty f6ksBody]) ++ ((f6mid ++ [f6comp]) ++ (f6setup ++ ([.loop .empty f6pileBody] ++ f6slot)))
        by simp only [List.append_assoc]]
    exact Runs.append R1 (Runs.append R2 (Runs.append R3 (Runs.append R4 R5)))
  · simp only [F6Writable, hashmapAddr, hitAddr, missAddr, BIG_HASH_SIZE] at ha
    rw [hM4f a (by simp only [hashmapAddr, BIG_HASH_SIZE]; omega),
      hM3f a (by simp only [F6Writable, hashmapAddr, hitAddr, missAddr, BIG_HASH_SIZE]; omega),
      hM2f' a (by simp only [missAddr]; omega) (by omega)]

end Wasm.Func6Miss
