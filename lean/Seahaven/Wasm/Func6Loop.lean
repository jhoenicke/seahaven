import Seahaven.Wasm.Func6Iter

/-!
# Func 6: the pile loop

`pile_loop`: the compiled `for pile < 10` loop (`.loop f6pileBody`) against the Lean
`forIn (List.range' i k) w (recBody …)`, by induction on the piles left.  Each iteration is
`iter_sim`; an iteration that ends the loop (`solvable == allkings`) leaves the inner block with
`br 0`, which the outer block absorbs; otherwise `pileTail` goes on to the next pile or, after
pile 9, falls out of the loop.
-/

namespace Wasm.Func6Loop

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry Func6KS Func6Prologue Func6Comp
  Func6PileCode Func6Dest Func6Movable Func6Move Func6DrainSpec Func6Rec Func6Iter

theorem LayoutAt.congr6 {M M' : ByteArray} {g : Globals} (h : LayoutAt M g) (hs : M'.size = M.size)
    (hc : ∀ a, 2098624 ≤ a → a < 2098802 → M'.get! a = M.get! a) : LayoutAt M' g where
  size := by rw [hs]; exact h.size
  pos2card p d hp hd := by
    rw [MidSim.u8_congr (hc _ (by simp only [pos2cardAddr]; omega) (by simp only [pos2cardAddr]; omega))]
    exact h.pos2card p d hp hd
  card2pile c hc' := by
    rw [MidSim.u8_congr (hc _ (by simp only [card2pileAddr]; omega) (by simp only [card2pileAddr]; omega))]
    exact h.card2pile c hc'
  card2depth c hc' := by
    rw [MidSim.u8_congr (hc _ (by simp only [card2depthAddr]; omega) (by simp only [card2depthAddr]; omega))]
    exact h.card2depth c hc'

theorem runs_single_abrupt {σ} {env : Env σ} {i : Instr} {rest : List Instr} {c c1 : Cfg σ} {l : Nat}
    (h : Runs env [i] c (.br l, c1)) : Runs env (i :: rest) c (.br l, c1) := by
  obtain ⟨s1, c2, h1, h2⟩ := runs_cons_inv h
  rcases h2 with ⟨rfl, f, hf⟩ | ⟨hne, he⟩
  · cases f with
    | zero => simp [execList] at hf
    | succ f => simp [execList] at hf
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact Runs.cons_abrupt h1 hne

set_option maxRecDepth 100000 in
theorem pIter_writes : ∀ j ∈ [0, 2, 12, 15, 16, 17, 19, 20, 26, 27, 28, 29, 32, 33],
    Wasm.writesL [.block .empty pIter] j = false := by decide

/-- The locals the pile loop never writes. -/
def pileFixed : List Nat := [0, 2, 15, 16, 17, 19, 20, 26, 27, 28, 29, 32, 33]

theorem pile_loop {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun2 : env.module.funcs[0]? = some SolverCode.func2)
    (hty2 : env.module.types[2]? = some ⟨[.i32, .i32], [.i32]⟩)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (hdrain : DrainSim6) (m : Nat) (hIH : ContractAt env m)
    (st : Store σ) (g : Globals) (p : PosType) (ki : KingInfo) (comp allk : UInt16) (P F : Nat)
    (hwf : WellFormedLayout g) (hcan : IsCanonicalPos g p) (hkiloc : PossibleKingsLocal p ki)
    (hreal : ∀ q dd (hq : q < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[q]'hq)[dd]'hd).toNat ∧ ((g.pos2card[q]'hq)[dd]'hd).toNat < 64)
    (hDS : SolverSpec.DepthSum p ≤ m) (hcomp : comp.toNat < 256) (hallk : allk.toNat < 256)
    (hSPg : st.globals = #[.i32 (BitVec.ofNat 32 F)])
    (hF : 2099400 + 48 * m ≤ F) (hFP : F + 48 ≤ P) (hP : P + 36 ≤ stackTop) (hsz0 : stackTop ≤ st.mem.size)
    (hsz : st.mem.size < 2 ^ 32) :
    ∀ k i (w : UInt16) (g₁ : Globals) (M : ByteArray) (ls : List Val) (v : UInt16) (gl : Globals),
      i + k = 10 → 0 < k →
      (∃ hm, g₁ = { g with hashmap := hm }) → M.size = st.mem.size →
      (∀ a, ¬ (F6Writable F m a ∨ (F ≤ a ∧ a < F + 36)) → M.get! a = st.mem.get! a) →
      HashAt M g₁.hashmap → PosAt st.mem P p → LayoutAt st.mem g → TablesAt st.mem →
      (∀ c, c < 6 → st.mem.get! (F + 40 + c) = ki.possibleKings.toArray.getD c 0) →
      ls.length = 35 → ls[0]? = some (.i32 (BitVec.ofNat 32 P)) →
      ls[2]? = some (.i32 (BitVec.ofNat 32 F)) → ls[9]? = some (.i32 (BitVec.ofNat 32 w.toNat)) →
      ls[12]? = some (.i32 (BitVec.ofNat 32 i)) →
      ls[15]? = some (.i32 (BitVec.ofNat 32 allk.toNat)) → ls[16]? = some (.i32 (BitVec.ofNat 32 comp.toNat)) →
      ls[17]? = some (.i32 (BitVec.ofNat 32 (F + 4))) → ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))) →
      ls[20]? = some (.i32 (BitVec.ofNat 32 (F + 14))) →
      ls[26]? = some (.i32 (BitVec.ofNat 32 (closureInfoOf p).shiftValue.toNat)) →
      ls[27]? = some (.i32 (BitVec.ofNat 32 (P + 4))) → ls[28]? = some (.i32 (BitVec.ofNat 32 (F + 28))) →
      ls[29]? = some (.i32 (BitVec.ofNat 32 (F + 24))) → ls[32]? = some (.i32 (BitVec.ofNat 32 (P + 14))) →
      ls[33]? = some (.i32 (BitVec.ofNat 32 (F + 18))) →
      forIn (List.range' i k) w (recBody recCheckSolvable p (closureInfoOf p) ki comp allk) g₁ = .ok v gl →
      ∃ (M' : ByteArray) (ls' : List Val),
        Runs env [.loop .empty f6pileBody] ⟨{ st with mem := M }, ls, []⟩ (.normal, ⟨{ st with mem := M' }, ls', []⟩) ∧
        (∃ hm, gl = { g with hashmap := hm }) ∧ M'.size = st.mem.size ∧ HashAt M' gl.hashmap ∧
        (∀ a, ¬ (F6Writable F m a ∨ (F ≤ a ∧ a < F + 36)) → M'.get! a = st.mem.get! a) ∧
        ls'.length = 35 ∧ ls'[9]? = some (.i32 (BitVec.ofNat 32 v.toNat)) ∧
        (∀ j ∈ pileFixed, ls'[j]? = ls[j]?) := by
  unfold stackTop at hP hsz0
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro i w g₁ M ls v gl hik _ hg₁ hMs hMf hhm hpos hlay htab hki hlen hl0 hl2 hl9 hl12 hl15 hl16 hl17 hl19
      hl20 hl26 hl27 hl28 hl29 hl32 hl33 H
    obtain ⟨hm₁, rfl⟩ := hg₁
    -- what the current memory still holds
    have hfix : ∀ a, (a < 1472 ∨ (2098624 ≤ a ∧ a < 2098804) ∨ F + 36 ≤ a) → M.get! a = st.mem.get! a :=
      fun a ha => hMf a (by simp only [F6Writable, hashmapAddr, hitAddr, missAddr, BIG_HASH_SIZE]; omega)
    have hposM : PosAt M P p := DrainStep.PosAt.congr hpos (fun a h1 h2 => hfix a (Or.inr (Or.inr (by omega))))
    have hlayM : LayoutAt M { g with hashmap := hm₁ } := LayoutAt.congr6 (g := { g with hashmap := hm₁ }) ⟨hlay.size, hlay.pos2card, hlay.card2pile, hlay.card2depth⟩ hMs (fun a h1 h2 => hfix a (by omega))
    have htabM : TablesAt M := TablesAt.congr6 htab (fun a ha => hfix a (Or.inl ha))
    have hkiM : ∀ c, c < 6 → M.get! (F + 40 + c) = ki.possibleKings.toArray.getD c 0 := fun c hc => by
      rw [hfix _ (Or.inr (Or.inr (by omega)))]; exact hki c hc
    rw [List.range'_succ, List.forIn_cons] at H
    cases hb : recBody recCheckSolvable p (closureInfoOf p) ki comp allk i w { g with hashmap := hm₁ } with
    | error e t => simp only [bind, EStateM.bind, hb] at H; exact absurd H (by simp)
    | ok r g₂ =>
    simp only [bind, EStateM.bind, hb] at H
    obtain ⟨hg₂, M2, L2, Rit, hL2len, hL2_9, hM2s, hhm2, hM2f⟩ := iter_sim env himp hfun2 hty2 hfun6 hty0 hdrain m hIH
      st { g with hashmap := hm₁ } g₂ p ki comp allk w i r P F M ls (hwf.set_hashmap hm₁) (hcan.set_hashmap hm₁)
      hkiloc hreal hDS (by omega) hcomp hallk hb hSPg hF hFP (by unfold stackTop; omega) (by unfold stackTop; omega)
      (by omega) hposM hlayM htabM hhm hkiM hlen hl0 hl2 hl9 hl12 hl15 hl16 hl17 hl19 hl20 hl26 hl27 hl28 hl29 hl32 hl33
    have hfrL : ∀ j, Wasm.writesL [.block .empty pIter] j = false → L2[j]? = ls[j]? :=
      fun j hj => (Runs.locals_frame env Rit j hj).1
    have hM2f' : ∀ a, ¬ (F6Writable F m a ∨ (F ≤ a ∧ a < F + 36)) → M2.get! a = st.mem.get! a := fun a ha => by
      rw [hM2f a ha, hMf a ha]
    obtain ⟨hm₂, rfl⟩ := hg₂
    have hbodyEq : f6pileBody = [.block .empty ([.block .empty pIter] ++ pileTail)] := f6pileBody_eq
    cases r with
    | done v' =>
      simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at H
      obtain ⟨rfl, rfl⟩ := H
      refine ⟨M2, L2, ?_, ⟨hm₂, rfl⟩, by omega, hhm2, hM2f', hL2len, hL2_9, fun j hj => ?_⟩
      · refine loop_exit0 ?_ (Runs.nil _)
        rw [hbodyEq]
        apply Runs.block_head (np := 0) (nr := 0) (by rfl) (sig := .br 0)
          (c1 := ⟨{ st with mem := M2 }, L2, []⟩)
        · exact runs_single_abrupt Rit
        · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
          exact Runs.nil _
      · simp only [pileFixed, List.mem_cons, List.not_mem_nil, or_false] at hj
        exact hfrL _ (pIter_writes _ (by simp only [List.mem_cons]; omega))
    | yield w' =>
      simp only at H
      have hfx : ∀ j ∈ [0, 2, 12, 15, 16, 17, 19, 20, 26, 27, 28, 29, 32, 33], L2[j]? = ls[j]? :=
        fun j hj => hfrL j (pIter_writes j hj)
      have h12 : L2[12]? = some (.i32 (BitVec.ofNat 32 i)) := by rw [hfx 12 (by simp)]; exact hl12
      -- `pileTail`: the next pile
      have htail : Runs env pileTail ⟨{ st with mem := M2 }, L2, []⟩
          (if i + 1 = 10 then .normal else .br 1, ⟨{ st with mem := M2 }, L2.set 12 (.i32 (BitVec.ofNat 32 (i + 1))), []⟩) := by
        simp only [pileTail]
        kstep [h12, hL2len]
        kstep [hL2len]
        kstep [hL2len]
        kstep [hL2len]
        kstep [hL2len]
        kstep [hL2len]
        by_cases hlast : i = 9
        · subst hlast
          simp only [if_true]
          exact Runs.br_if_not (s := []) (by simp) (Runs.nil _)
        · simp only [hlast, if_false]
          have hne : ¬ BitVec.ofNat 32 (i + 1) = 10#32 := ofNat32_ne (b := 10) (by omega) (by decide) (by omega)
          exact Runs.br_if_taken (s := []) (v := 1#32) (by simp only [bne_iff_ne, ne_eq, hne]; rfl) (by decide)
      have hL3len : (L2.set 12 (.i32 (BitVec.ofNat 32 (i + 1)))).length = 35 := by simp [hL2len]
      have hL3k : ∀ j, j ≠ 12 → (L2.set 12 (.i32 (BitVec.ofNat 32 (i + 1))))[j]? = L2[j]? :=
        fun j hj => List.getElem?_set_ne (Ne.symm hj)
      by_cases hk0 : k = 0
      · subst hk0
        simp only [List.range'_zero, List.forIn_nil, pure, EStateM.pure, EStateM.Result.ok.injEq] at H
        obtain ⟨rfl, rfl⟩ := H
        rw [if_pos (by omega)] at htail
        refine ⟨M2, _, ?_, ⟨hm₂, rfl⟩, by omega, hhm2, hM2f', hL3len, by rw [hL3k 9 (by decide)]; exact hL2_9,
          fun j hj => ?_⟩
        · refine loop_exit0 ?_ (Runs.nil _)
          rw [hbodyEq]
          apply Runs.block_head (np := 0) (nr := 0) (by rfl) (sig := .normal)
          · exact Runs.append Rit htail
          · simp only [afterBlock, List.drop_zero, List.append_nil]
            exact Runs.nil _
        · simp only [pileFixed, List.mem_cons, List.not_mem_nil, or_false] at hj
          have hj' : j ≠ 12 := by omega
          have hjm : j ∈ [0, 2, 12, 15, 16, 17, 19, 20, 26, 27, 28, 29, 32, 33] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          rw [hL3k j hj', hfx j hjm]
      · rw [if_neg (by omega)] at htail
        have g3 : ∀ j ∈ [0, 2, 15, 16, 17, 19, 20, 26, 27, 28, 29, 32, 33],
            (L2.set 12 (.i32 (BitVec.ofNat 32 (i + 1))))[j]? = ls[j]? := fun j hj => by
          rw [hL3k j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega),
            hfx j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega)]
        obtain ⟨M', ls', R', hgl, hM's, hhm', hM'f, hls'len, hls'9, hls'fix⟩ := ih (i + 1) w' _ M2 _ v gl
          (by omega) (by omega) ⟨hm₂, rfl⟩ (by omega) hM2f' hhm2 hpos hlay htab hki hL3len
          (by rw [g3 0 (by simp)]; exact hl0) (by rw [g3 2 (by simp)]; exact hl2)
          (by rw [hL3k 9 (by decide)]; exact hL2_9) (by simp [hL2len])
          (by rw [g3 15 (by simp)]; exact hl15) (by rw [g3 16 (by simp)]; exact hl16)
          (by rw [g3 17 (by simp)]; exact hl17) (by rw [g3 19 (by simp)]; exact hl19)
          (by rw [g3 20 (by simp)]; exact hl20) (by rw [g3 26 (by simp)]; exact hl26)
          (by rw [g3 27 (by simp)]; exact hl27) (by rw [g3 28 (by simp)]; exact hl28)
          (by rw [g3 29 (by simp)]; exact hl29) (by rw [g3 32 (by simp)]; exact hl32)
          (by rw [g3 33 (by simp)]; exact hl33) H
        refine ⟨M', ls', ?_, hgl, hM's, hhm', hM'f, hls'len, hls'9, fun j hj => ?_⟩
        · refine loop_again0 ?_ R'
          rw [hbodyEq]
          apply Runs.block_head (np := 0) (nr := 0) (by rfl) (sig := .br 1)
          · exact Runs.append Rit htail
          · rfl
        · rw [hls'fix j hj, g3 j (by simpa [pileFixed] using hj)]

end Wasm.Func6Loop
