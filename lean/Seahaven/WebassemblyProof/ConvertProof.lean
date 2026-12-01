import Seahaven.WebassemblyProof.RecLoopProof
import Seahaven.ConvertSound

/-!
# `convert` refines `Solver.convertFromPilesKings`

The prologue and the depth and suit loops build `convertPre g pk` (the closed form of the
Lean function's first two loops, `ConvertPre.lean`) one step function at a time
(`cvInit`, `cvDepthStep`, `cvSuitStep`); then the cleanup loop and the drain call the
functions already proved.
-/

namespace Seahaven.WebassemblyProof.ConvertProof

open Wasm Solver SolverSpec Seahaven.Webassembly Layout Code Asm CleanupPileSim MoveAcesSim
  DrainSim

/-- The locals of `convert`: `p fk i d suit card ace`. -/
def cl (P fk i d suit card ace : Nat) : List Val :=
  [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 fk), .i32 (BitVec.ofNat 32 i),
   .i32 (BitVec.ofNat 32 d), .i32 (BitVec.ofNat 32 suit), .i32 (BitVec.ofNat 32 card),
   .i32 (BitVec.ofNat 32 ace)]

/-- The memory after the prologue. -/
def initMem (M : ByteArray) (P : Nat) : ByteArray :=
  writeLE (((M.set! (P + 34) (UInt8.ofNat 0)).set! (P + 32) (UInt8.ofNat 52)).set! (P + 33) (UInt8.ofNat 0)) P 4 0

theorem cv_init {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P : Nat) (hs : M.size = 2162688)
    (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) :
    Runs env Code.cvInit ⟨{ st with mem := M }, cl P 0 0 0 0 0 0, []⟩
      (.normal, ⟨{ st with mem := initMem M P }, cl P 65535 0 0 0 0 0, []⟩) := by
  simp only [Code.cvInit, cl, asm]
  iterate 16 hstep
  exact Runs.nil _

theorem init_pos {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) (hsz : P + 36 ≤ M.size) :
    PosAt (initMem M P) P (cvInit G) := by
  have k1 := PosAt.set_busyAces h 0 hsz
  have k2 := PosAt.set_usedSpace k1 52 (by simp; omega)
  have k3 := PosAt.set_freePiles k2 0 (by simp; omega)
  exact PosAt.set_hash k3 0 (by simp; omega)

/-- The memory after one pile of the depth loop. -/
def depthMem (M : ByteArray) (P i : Nat) : ByteArray :=
  writeLE (((M.set! (P + i + 4) (UInt8.ofNat (M.get! i).toNat)).set! (P + i + 14) (UInt8.ofNat 1)).set! (P + 32)
    (M.get! (P + 32) - UInt8.ofNat (M.get! i).toNat)) P 4
    ((readLE M P 4 + readLE M (i * 4 + 1296) 4 * (M.get! i).toNat) % 4294967296)

theorem cv_depth {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (P fk i d s c a : Nat)
    (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hi : i < 10) :
    Runs env Code.cvDepth ⟨{ st with mem := M }, cl P fk i d s c a, []⟩
      (if i + 1 < 10 then .br 0 else .normal,
        ⟨{ st with mem := depthMem M P i }, cl P fk (i + 1) (M.get! i).toNat s c a, []⟩) := by
  simp only [Code.cvDepth, cl, asm]
  iterate 36 hstep
  by_cases h : i + 1 < 10
  · simp only [h, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)

theorem depth_out {M : ByteArray} {P i : Nat} (hi : i < 10) (hsz : P + 36 ≤ M.size) :
    Outside P M (depthMem M P i) :=
  ((((Outside.refl P M).set _ ⟨by omega, by omega⟩).set _ ⟨by omega, by omega⟩).set _
    ⟨by omega, by omega⟩).write ⟨le_refl _, by omega⟩

theorem depth_pos {M : ByteArray} {P i : Nat} {G : PosType} (pk : Vector UInt8 11) (hi : i < 10)
    (h : PosAt M P G) (htab : TablesAt M) (hsz : P + 36 ≤ M.size)
    (hin : M.get! i = pk[i]'(by omega)) :
    PosAt (depthMem M P i) P (cvDepthStep pk i hi G) := by
  have k1 := PosAt.set_pileDepth h hi (pk[i]'(by omega)) hsz
  have k2 := PosAt.set_pileFlute k1 hi 1 (by simp; omega)
  have k3 := PosAt.set_usedSpace k2 (G.usedSpace - pk[i]'(by omega)) (by simp; omega)
  have k4 := PosAt.set_hash k3 (G.hash + (pileHashes[i]'hi) * (pk[i]'(by omega)).toUInt32) (by simp; omega)
  have hh : readLE M P 4 = G.hash.toNat := h.hash
  have hph : readLE M (i * 4 + 1296) 4 = (pileHashes[i]'hi).toNat := by
    have := htab.pileHashes i hi
    simp only [u32, pileHashesAddr] at this
    rw [show i * 4 + 1296 = 1296 + 4 * i by omega]; exact this
  have hv : (G.hash.toNat + (pileHashes[i]'hi).toNat * (pk[i]'(by omega)).toNat) % 4294967296 =
      (G.hash + (pileHashes[i]'hi) * (pk[i]'(by omega)).toUInt32).toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32]
    generalize (pileHashes[i]'hi).toNat * (pk[i]'(by omega)).toNat = X
    show _ = (G.hash.toNat + X % 4294967296) % 4294967296
    omega
  simp only [depthMem, hin, UInt8.ofNat_toNat, h.get_usedSpace, hh, hph, hv,
    show P + i + 4 = P + 4 + i by omega, show P + i + 14 = P + 14 + i by omega]
  exact k4

theorem Outside.tables' {P : Nat} {M0 M : ByteArray} (h : Outside P M0 M) (ht : TablesAt M0)
    (hP : 2098816 ≤ P) : TablesAt M :=
  ht.congr fun a ha => h.2 a (Or.inl (by simp [hashmapAddr] at ha; omega))

/-- **The depth loop**, from pile `i` on. -/
theorem depth_loop {σ} (env : Env σ) (st : Store σ) (M0 : ByteArray) (P fk s c a : Nat) (pk : Vector UInt8 11)
    (p0 : PosType) (hs0 : M0.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (htab0 : TablesAt M0) (hin : ∀ j (hj : j < 11), M0.get! j = pk[j]) :
    ∀ k i (M : ByteArray) (d : Nat), i + k = 10 → 0 < k → Outside P M0 M →
      PosAt M P (cvDepthUpTo pk p0 i) →
      ∃ (M' : ByteArray) (d' : Nat), Outside P M0 M' ∧ PosAt M' P (cvDepthUpTo pk p0 10) ∧
        RunsI env (.loop .empty Code.cvDepth) ⟨{ st with mem := M }, cl P fk i d s c a, []⟩
          (.normal, ⟨{ st with mem := M' }, cl P fk 10 d' s c a, []⟩) := by
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro i M d hik hk hO hpos
    have hi : i < 10 := by omega
    have hs : M.size = 2162688 := by rw [hO.1, hs0]
    have hR := cv_depth env st M P fk i d s c a hs hP hPs hi
    have hin' : M.get! i = pk[i]'(by omega) := by rw [hO.2 i (Or.inl (by omega))]; exact hin i (by omega)
    have hpos' := depth_pos pk hi hpos (Outside.tables' hO htab0 hP) (by omega) hin'
    rw [← cvDepthUpTo_succ pk p0 hi] at hpos'
    have hO' : Outside P M0 (depthMem M P i) := hO.trans (depth_out hi (by omega))
    by_cases hk0 : k = 0
    · subst hk0
      have h10 : i + 1 = 10 := by omega
      rw [if_neg (by omega)] at hR
      rw [h10] at hpos' hR
      have hE := RunsI.loop_exit (env := env) (np := 0) (nr := 0) (bt := .empty) (body := Code.cvDepth)
        (c := ⟨{ st with mem := M }, cl P fk i d s c a, []⟩) rfl hR
      exact ⟨depthMem M P i, (M.get! i).toNat, hO', hpos', hE⟩
    · rw [if_pos (by omega)] at hR
      obtain ⟨M', d', hO'', hpos'', hL⟩ := ih (i + 1) (depthMem M P i) (M.get! i).toNat (by omega) (by omega)
        hO' hpos'
      exact ⟨M', d', hO'', hpos'', RunsI.loop_again (np := 0) (nr := 0) rfl hR hL⟩

theorem card_eq {su v : Nat} (hsu : su < 4) (hv : v < 16) :
    CARD (UInt8.ofNat su) (UInt8.ofNat v) = UInt8.ofNat (su * 16 + v) := by
  apply UInt8.toNat_inj.1
  rw [cv_card_toNat hsu hv, UInt8.toNat_ofNat']; omega

/-- Freeness of card `c` as the wasm tests it. -/
theorem freeAt_iff (g : Globals) (d : Vector UInt8 10) (c : Nat) (hc : c < 64)
    (hp : (g.card2pile[c]'hc).toNat < 10) :
    freeAt g d (UInt8.ofNat c) ↔ (d[(g.card2pile[c]'hc).toNat]'hp).toNat ≤ (g.card2depth[c]'hc).toNat := by
  have hc' : (UInt8.ofNat c).toNat = c := by rw [UInt8.toNat_ofNat']; omega
  have hp' : (g.card2pile.get ⟨c, hc⟩).toNat < 10 := hp
  unfold freeAt
  simp only [hc', hc, dif_pos]
  rw [dif_pos hp']
  exact Iff.rfl

/-- The three bytes the freeness test reads. -/
theorem free_bytes {M : ByteArray} {P : Nat} {g : Globals} {G : PosType} (hg : LayoutAt M g)
    (hpos : PosAt M P G) (hpiles : PileIdx g) (c : Nat) (hc : c < 64) :
    M.get! (c + 2098688) = g.card2depth[c]'hc ∧ M.get! (c + 2098624) = g.card2pile[c]'hc ∧
      M.get! (P + (g.card2pile[c]'hc).toNat + 4) = G.pileDepth[(g.card2pile[c]'hc).toNat]'(hpiles c hc) := by
  have e1 : c + 2098688 = card2depthAddr + c := by simp [card2depthAddr]; omega
  have e2 : c + 2098624 = card2pileAddr + c := by simp [card2pileAddr]; omega
  refine ⟨get!_of_u8 (by rw [e1]; exact hg.card2depth c hc), get!_of_u8 (by rw [e2]; exact hg.card2pile c hc), ?_⟩
  rw [show P + (g.card2pile[c]'hc).toNat + 4 = P + 4 + (g.card2pile[c]'hc).toNat by omega]
  exact hpos.get_pileDepth (hpiles c hc)

/-- **The foundation walk**: from `ace = su·16 + 1 + j` up to the first card that is not free.
Stated for any `A` with the `runLen` properties of `cvAceVal`. -/
theorem ace_walk {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (g : Globals) (G : PosType)
    (P fk i dd su A : Nat) (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hsu : su < 4) (hg : LayoutAt M g) (hpos : PosAt M P G) (hpiles : PileIdx g)
    (hA13 : A ≤ 13) (hhold : ∀ j < A, aceFree g G.pileDepth su j)
    (hstop : A < 13 → ¬ aceFree g G.pileDepth su A) :
    ∀ n j, A - j = n → j ≤ A →
      RunsI env (.loop .empty Code.cvAce)
        ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13) (su * 16 + 1 + j), []⟩
        (.br 0, ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13) (su * 16 + 1 + A), []⟩) := by
  -- the test, for a card below the king
  have hfree : ∀ j (hj : j < 13), (aceFree g G.pileDepth su j ↔
      (G.pileDepth[(g.card2pile[su * 16 + 1 + j]'(by omega)).toNat]'(hpiles _ (by omega))).toNat ≤
        (g.card2depth[su * 16 + 1 + j]'(by omega)).toNat) := by
    intro j hj
    simp only [aceFree, card_eq hsu (show j + 1 < 16 by omega),
      show su * 16 + (j + 1) = su * 16 + 1 + j by omega]
    exact freeAt_iff g G.pileDepth _ (by omega) (hpiles _ (by omega))
  intro n
  induction n with
  | zero =>
    intro j hj hjA
    obtain rfl : j = A := by omega
    refine RunsI.loop_out (np := 0) (nr := 0) (k := 0) (bt := .empty)
      (c := ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13) (su * 16 + 1 + j), []⟩)
      (c1 := ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13) (su * 16 + 1 + j), []⟩) rfl ?_
    simp only [Code.cvAce, cl, asm, List.cons_append, List.nil_append]
    by_cases h13 : j = 13
    · iterate 3 hstep
      have hgt : (decide (su * 16 + 1 + j > su * 16 + 13)) = true := by
        simp only [decide_eq_true_eq]; omega
      simp only [hgt, if_true]
      exact Runs.br_if_taken rfl (by decide)
    · have hc : su * 16 + 1 + j < 64 := by omega
      obtain ⟨h1, h2, h3⟩ := free_bytes hg hpos hpiles _ hc
      have hp10 := hpiles _ hc
      have hnf := (hfree j (by omega)).not.1 (hstop (by omega))
      iterate 3 hstep
      have hgt : (decide (su * 16 + 1 + j > su * 16 + 13)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [hgt, Bool.false_eq_true, if_false]
      refine Runs.br_if_not rfl ?_
      iterate 8 hstep [h1, h2, h3]
      have hlt : decide ((g.card2depth[su * 16 + 1 + j]'hc).toNat <
          (G.pileDepth[(g.card2pile[su * 16 + 1 + j]'hc).toNat]'hp10).toNat) = true := by
        simp only [decide_eq_true_eq]; omega
      simp only [hlt, if_true]
      exact Runs.br_if_taken rfl (by decide)
  | succ n ih =>
    intro j hj hjA
    have hjA' : j < A := by omega
    have hc : su * 16 + 1 + j < 64 := by omega
    obtain ⟨h1, h2, h3⟩ := free_bytes hg hpos hpiles _ hc
    have hp10 := hpiles _ hc
    have hf := (hfree j (by omega)).1 (hhold j hjA')
    have hbody : Runs env Code.cvAce
        ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13) (su * 16 + 1 + j), []⟩
        (.br 0, ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13) (su * 16 + 1 + (j + 1)), []⟩) := by
      simp only [Code.cvAce, cl, asm, List.cons_append, List.nil_append]
      iterate 3 hstep
      have hgt : (decide (su * 16 + 1 + j > su * 16 + 13)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [hgt, Bool.false_eq_true, if_false]
      refine Runs.br_if_not rfl ?_
      iterate 8 hstep [h1, h2, h3]
      have hlt : decide ((g.card2depth[su * 16 + 1 + j]'hc).toNat <
          (G.pileDepth[(g.card2pile[su * 16 + 1 + j]'hc).toNat]'hp10).toNat) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [hlt, Bool.false_eq_true, if_false]
      refine Runs.br_if_not rfl ?_
      iterate 6 hstep
      rw [show su * 16 + 1 + j + 1 = su * 16 + 1 + (j + 1) by omega]
      exact Runs.br_head _
    exact RunsI.loop_again (np := 0) (nr := 0) rfl hbody (ih (j + 1) (by omega) (by omega))

/-- **The king walk**: from `card = su·16 + 13 - t` down to the first card that is not free. -/
theorem king_walk {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (g : Globals) (G : PosType)
    (P fk i dd su a R : Nat) (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hsu : su < 4) (hg : LayoutAt M g) (hpos : PosAt M P G) (hpiles : PileIdx g)
    (hR : R ≤ 12) (hhold : ∀ t < R, kingFree g G.pileDepth su t)
    (hstop : ¬ kingFree g G.pileDepth su R) :
    ∀ n t, R - t = n → t ≤ R →
      RunsI env (.loop .empty Code.cvKing)
        ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13 - t) a, []⟩
        (.br 0, ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13 - R) a, []⟩) := by
  have hfree : ∀ t (ht : t ≤ 12), (kingFree g G.pileDepth su t ↔
      (G.pileDepth[(g.card2pile[su * 16 + 13 - t]'(by omega)).toNat]'(hpiles _ (by omega))).toNat ≤
        (g.card2depth[su * 16 + 13 - t]'(by omega)).toNat) := by
    intro t ht
    simp only [kingFree, card_eq hsu (show 13 - t < 16 by omega),
      show su * 16 + (13 - t) = su * 16 + 13 - t by omega]
    exact freeAt_iff g G.pileDepth _ (by omega) (hpiles _ (by omega))
  intro n
  induction n with
  | zero =>
    intro t ht htR
    obtain rfl : t = R := by omega
    refine RunsI.loop_out (np := 0) (nr := 0) (k := 0) (bt := .empty)
      (c := ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13 - t) a, []⟩)
      (c1 := ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13 - t) a, []⟩) rfl ?_
    have hc : su * 16 + 13 - t < 64 := by omega
    obtain ⟨h1, h2, h3⟩ := free_bytes hg hpos hpiles _ hc
    have hp10 := hpiles _ hc
    have hnf := (hfree t hR).not.1 hstop
    simp only [Code.cvKing, cl, asm, List.cons_append, List.nil_append]
    iterate 8 hstep [h1, h2, h3]
    have hlt : decide ((g.card2depth[su * 16 + 13 - t]'hc).toNat <
        (G.pileDepth[(g.card2pile[su * 16 + 13 - t]'hc).toNat]'hp10).toNat) = true := by
      simp only [decide_eq_true_eq]; omega
    simp only [hlt, if_true]
    exact Runs.br_if_taken rfl (by decide)
  | succ n ih =>
    intro t ht htR
    have htR' : t < R := by omega
    have hc : su * 16 + 13 - t < 64 := by omega
    have h1c : 1 ≤ su * 16 + 13 - t := by omega
    obtain ⟨h1, h2, h3⟩ := free_bytes hg hpos hpiles _ hc
    have hp10 := hpiles _ hc
    have hf := (hfree t (by omega)).1 (hhold t htR')
    have hbody : Runs env Code.cvKing
        ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13 - t) a, []⟩
        (.br 0, ⟨{ st with mem := M }, cl P fk i dd su (su * 16 + 13 - (t + 1)) a, []⟩) := by
      simp only [Code.cvKing, cl, asm, List.cons_append, List.nil_append]
      iterate 8 hstep [h1, h2, h3]
      have hlt : decide ((g.card2depth[su * 16 + 13 - t]'hc).toNat <
          (G.pileDepth[(g.card2pile[su * 16 + 13 - t]'hc).toNat]'hp10).toNat) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [hlt, Bool.false_eq_true, if_false]
      refine Runs.br_if_not rfl ?_
      iterate 6 hstep
      rw [show su * 16 + 13 - t - 1 = su * 16 + 13 - (t + 1) by omega]
      exact Runs.br_head _
    exact RunsI.loop_again (np := 0) (nr := 0) rfl hbody (ih (t + 1) (by omega) (by omega))

/-- The memory after one suit. -/
def aceMem (M : ByteArray) (P su A : Nat) (u : UInt8) : ByteArray :=
  (M.set! (P + su + 24) (UInt8.ofNat (su * 16 + A))).set! (P + 32) (u - UInt8.ofNat ((su * 16 + A) % 16))

def suitMem (M : ByteArray) (P su A K : Nat) (u : UInt8) : ByteArray :=
  (aceMem M P su A u).set! (P + su + 28) (UInt8.ofNat (su * 16 + K))

/-- The king value the code computes. -/
def kVal (A R : Nat) : Nat := if A < 13 then 13 - R else 13

theorem cv_suit {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (g : Globals) (G : PosType)
    (P fk i dd su c0 a0 A R : Nat) (hs : M.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hsu : su < 4) (hg : LayoutAt M g) (hpos : PosAt M P G) (hpiles : PileIdx g)
    (hA13 : A ≤ 13) (hhold : ∀ j < A, aceFree g G.pileDepth su j)
    (hstop : A < 13 → ¬ aceFree g G.pileDepth su A)
    (hR : A < 13 → R ≤ 12) (hkhold : ∀ t < R, kingFree g G.pileDepth su t)
    (hkstop : A < 13 → ¬ kingFree g G.pileDepth su R) :
    Runs env Code.cvSuit ⟨{ st with mem := M }, cl P fk i dd su c0 a0, []⟩
      (if su + 1 < 4 then .br 0 else .normal, ⟨{ st with mem := suitMem M P su A (kVal A R) G.usedSpace },
        cl P fk i dd (su + 1) (su * 16 + kVal A R) (su * 16 + A), []⟩) := by
  simp only [Code.cvSuit, cl, asm, List.cons_append, List.nil_append]
  iterate 12 hstep
  have hW := ace_walk env st M g G P fk i dd su A hs hP hPs hsu hg hpos hpiles hA13 hhold hstop A 0
    (by omega) (by omega)
  simp only [Nat.add_zero] at hW
  refine CleanupPileSim.block_loop hW ?_
  simp only [cl]
  have hA1 : 1 ≤ su * 16 + 1 + A := by omega
  iterate 6 hstep
  rw [show su * 16 + 1 + A - 1 = su * 16 + A by omega]
  have hu := hpos.get_usedSpace
  iterate 16 hstep [hu]
  -- the memory the king walk sees
  have hpos1 := PosAt.set_usedSpace (PosAt.set_aces hpos hsu (UInt8.ofNat (su * 16 + A)) (by omega))
    (G.usedSpace - UInt8.ofNat ((su * 16 + A) % 16)) (by simp; omega)
  rw [show P + 24 + su = P + su + 24 by omega] at hpos1
  have hs1 : ((M.set! (P + su + 24) (UInt8.ofNat (su * 16 + A))).set! (P + 32)
      (G.usedSpace - UInt8.ofNat ((su * 16 + A) % 16))).size = 2162688 := by simp [hs]
  have hg1 : LayoutAt ((M.set! (P + su + 24) (UInt8.ofNat (su * 16 + A))).set! (P + 32)
      (G.usedSpace - UInt8.ofNat ((su * 16 + A) % 16))) g :=
    hg.congr (by simp) fun a h1 h2 => by
      simp [arenaAddr, card2pileAddr] at h1 h2
      rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), ByteArray.get!_set!_ne _ _ _ _ (by omega)]
  by_cases hA : A < 13
  · have hdec : decide (su * 16 + A < su * 16 + 13) = true := by simp only [decide_eq_true_eq]; omega
    simp only [hdec, if_true]
    have hK := king_walk env st _ g _ P fk i dd su (su * 16 + A) R hs1 hP hPs hsu hg1 hpos1 hpiles (hR hA)
      hkhold (hkstop hA) R 0 (by omega) (by omega)
    simp only [Nat.sub_zero] at hK
    refine Runs.if_then (c1 := ⟨{ st with mem := aceMem M P su A G.usedSpace },
      cl P fk i dd su (su * 16 + 13 - R) (su * 16 + A), []⟩) rfl (by decide) ?thn ?rest
    case thn =>
      exact CleanupPileSim.block_loop hK (Runs.nil _)
    simp only [cl, suitMem, aceMem]
    iterate 11 hstep
    have hk : kVal A R = 13 - R := by simp [kVal, hA]
    rw [hk, show su * 16 + 13 - R = su * 16 + (13 - R) by have := hR hA; omega]
    by_cases h4 : su + 1 < 4
    · simp only [h4, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
    · simp only [h4, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)
  · have hdec : decide (su * 16 + A < su * 16 + 13) = false := by simp only [decide_eq_false_iff_not]; omega
    simp only [hdec, Bool.false_eq_true, if_false]
    refine MoveSim.skip_if ?_
    simp only [suitMem, aceMem]
    iterate 11 hstep
    have hk : kVal A R = 13 := by simp [kVal, hA]
    rw [hk]
    by_cases h4 : su + 1 < 4
    · simp only [h4, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
    · simp only [h4, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)

theorem suit_out {M : ByteArray} {P su A K : Nat} {u : UInt8} (hsu : su < 4) (hsz : P + 36 ≤ M.size) :
    Outside P M (suitMem M P su A K u) :=
  (((Outside.refl P M).set _ ⟨by omega, by omega⟩).set _ ⟨by omega, by omega⟩).set _ ⟨by omega, by omega⟩

theorem suit_pos {M : ByteArray} {P su : Nat} {g : Globals} {G : PosType} (hsu : su < 4)
    (h : PosAt M P G) (hsz : P + 36 ≤ M.size) :
    PosAt (suitMem M P su (cvAceVal g G.pileDepth su)
      (kVal (cvAceVal g G.pileDepth su) (cvKingRun g G.pileDepth su)) G.usedSpace) P (cvSuitStep g su hsu G) := by
  have hA := cvAceVal_le_13 g G.pileDepth su
  have hK : kVal (cvAceVal g G.pileDepth su) (cvKingRun g G.pileDepth su) = cvKingVal g G.pileDepth su := by
    unfold kVal cvKingVal
    by_cases h13 : cvAceVal g G.pileDepth su = 13
    · simp [h13]
    · simp [h13, show cvAceVal g G.pileDepth su < 13 by omega]
  have hKle : cvKingVal g G.pileDepth su ≤ 13 := by unfold cvKingVal; split <;> omega
  have k1 := PosAt.set_aces h hsu (CARD (UInt8.ofNat su) (UInt8.ofNat (cvAceVal g G.pileDepth su))) hsz
  have k2 := PosAt.set_usedSpace k1 (G.usedSpace - UInt8.ofNat (cvAceVal g G.pileDepth su)) (by simp; omega)
  have k3 := PosAt.set_kings k2 hsu (CARD (UInt8.ofNat su) (UInt8.ofNat (cvKingVal g G.pileDepth su)))
    (by simp; omega)
  simp only [suitMem, aceMem, hK, show (su * 16 + cvAceVal g G.pileDepth su) % 16 = cvAceVal g G.pileDepth su by omega,
    show P + su + 24 = P + 24 + su by omega, show P + su + 28 = P + 28 + su by omega]
  rw [← card_eq hsu (show cvAceVal g G.pileDepth su < 16 by omega),
    ← card_eq hsu (show cvKingVal g G.pileDepth su < 16 by omega)]
  exact k3

/-- **The suit loop**, from suit `su` on. -/
theorem suit_loop {σ} (env : Env σ) (st : Store σ) (M0 : ByteArray) (g : Globals) (P fk i dd : Nat)
    (p0 : PosType) (hs0 : M0.size = 2162688) (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688)
    (hg0 : LayoutAt M0 g) (hpiles : PileIdx g) :
    ∀ k su (M : ByteArray) (c a : Nat), su + k = 4 → 0 < k → Outside P M0 M →
      PosAt M P (cvSuitUpTo g p0 su) →
      ∃ (M' : ByteArray) (c' a' : Nat), Outside P M0 M' ∧ PosAt M' P (cvSuitUpTo g p0 4) ∧
        RunsI env (.loop .empty Code.cvSuit) ⟨{ st with mem := M }, cl P fk i dd su c a, []⟩
          (.normal, ⟨{ st with mem := M' }, cl P fk i dd 4 c' a', []⟩) := by
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro su M c a hk hk0 hO hpos
    have hsu : su < 4 := by omega
    have hs : M.size = 2162688 := by rw [hO.1, hs0]
    have hg : LayoutAt M g :=
      hg0.congr hO.1 fun x _ hx => hO.2 x (Or.inl (by simp [arenaAddr] at hx; omega))
    have hA := cvAceVal_le_13 g (cvSuitUpTo g p0 su).pileDepth su
    have hR := cv_suit env st M g (cvSuitUpTo g p0 su) P fk i dd su c a
      (cvAceVal g (cvSuitUpTo g p0 su).pileDepth su) (cvKingRun g (cvSuitUpTo g p0 su).pileDepth su)
      hs hP hPs hsu hg hpos hpiles hA (runLen_holds _ 13) (fun h => runLen_stop _ 13 h)
      (fun h => cvKingRun_le g _ su h) (runLen_holds _ 13)
      (fun h => runLen_stop _ 13 (by have := cvKingRun_le g (cvSuitUpTo g p0 su).pileDepth su h
                                     exact Nat.lt_of_le_of_lt this (by decide)))
    have hpos' := suit_pos (g := g) hsu hpos (by omega)
    rw [← cvSuitUpTo_succ g p0 hsu] at hpos'
    have hO' := hO.trans (suit_out (A := cvAceVal g (cvSuitUpTo g p0 su).pileDepth su)
      (K := kVal (cvAceVal g (cvSuitUpTo g p0 su).pileDepth su) (cvKingRun g (cvSuitUpTo g p0 su).pileDepth su))
      (u := (cvSuitUpTo g p0 su).usedSpace) hsu (by omega))
    by_cases hk1 : k = 0
    · subst hk1
      have h4 : su + 1 = 4 := by omega
      rw [if_neg (by omega)] at hR
      rw [h4] at hpos' hR
      have hE := RunsI.loop_exit (env := env) (np := 0) (nr := 0) (bt := .empty) (body := Code.cvSuit)
        (c := ⟨{ st with mem := M }, cl P fk i dd su c a, []⟩) rfl hR
      exact ⟨_, _, _, hO', hpos', hE⟩
    · rw [if_pos (by omega)] at hR
      obtain ⟨M', c', a', hO'', hpos'', hL⟩ := ih (su + 1) _ _ _ (by omega) (by omega) hO' hpos'
      exact ⟨M', c', a', hO'', hpos'', RunsI.loop_again (np := 0) (nr := 0) rfl hR hL⟩

theorem cv_clean {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ) (M M' : ByteArray)
    (P k d su c a : Nat) (fk fk0 : UInt16) (hk : k < 10)
    (hcall : Calls env fCleanupPile [.i32 (BitVec.ofNat 32 P), .i32 (BitVec.ofNat 32 k)] { st with mem := M }
      ([.i32 (BitVec.ofNat 32 fk0.toNat)], { st with mem := M' })) :
    Runs env Code.cvClean ⟨{ st with mem := M }, cl P fk.toNat k d su c a, []⟩
      (if k + 1 < 10 then .br 0 else .normal,
        ⟨{ st with mem := M' }, cl P (fk &&& fk0).toNat (k + 1) d su c a, []⟩) := by
  have h1 := fk.toNat_lt
  have h2 := fk0.toNat_lt
  simp only [Code.cvClean, cl, asm]
  iterate 3 hstep
  refine Runs.cons (RunsI.call (cleanupPile_ftype hmod) hcall) ?_
  simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.length_cons, List.length_nil]
  iterate 8 hstep
  rw [← UInt16.toNat_and]
  by_cases h : k + 1 < 10
  · simp only [h, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)

/-- **The cleanup loop**, forward: Lean's run and the wasm's together. -/
theorem clean_loop {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ) (M0 : ByteArray)
    (g : Globals) (P d su c a : Nat) (hwf : WellFormedLayout g) (hs0 : M0.size = 2162688)
    (hP : 2098816 ≤ P) (hPs : P + 36 ≤ 2162688) (hg0 : LayoutAt M0 g) (htab0 : TablesAt M0) :
    ∀ n k, k + n = 10 → 0 < n → ∀ (fk : UInt16) (q : PosType) (M : ByteArray), MergedUpTo g q k →
      Outside P M0 M → PosAt M P q →
      ∃ (fk' : UInt16) (q' : PosType) (M' : ByteArray),
        forIn (List.range' k n) fk cvCleanupBody (g, q) = .ok fk' (g, q') ∧ MergedUpTo g q' 10 ∧
        Outside P M0 M' ∧ PosAt M' P q' ∧
        RunsI env (.loop .empty Code.cvClean) ⟨{ st with mem := M }, cl P fk.toNat k d su c a, []⟩
          (.normal, ⟨{ st with mem := M' }, cl P fk'.toNat 10 d su c a, []⟩) := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro k hk hn fk q M hq hO hpos
    have hklt : k < 10 := by omega
    have hku := ofNat_pile_toNat hklt
    have hs : M.size = 2162688 := by rw [hO.1, hs0]
    have hg : LayoutAt M g :=
      hg0.congr hO.1 fun x _ hx => hO.2 x (Or.inl (by simp [arenaAddr] at hx; omega))
    have htab := Outside.tables' hO htab0 hP
    obtain ⟨fk0, q1, hrun1, hq1, -⟩ := solverCleanupPile_step g q k hklt hwf hq
    have hd5 : (q.pileDepth[(UInt32.ofNat k).toNat]'(by rw [hku]; exact hklt)).toNat ≤ 5 := by
      have := hq.1.pileDepth_bound ⟨(UInt32.ofNat k).toNat, by rw [hku]; exact hklt⟩
      exact this
    obtain ⟨fk0', q1', M1, hrun1', hcall, hpos1, hO1⟩ := cleanup_sim env hmod { st with mem := M } g q P
      (UInt32.ofNat k) hg htab hpos (realCards_of_wf hwf) (pileIdx_of_wf hwf) hP (by rw [KingSpaceSim.memBytes_eq]; omega)
      (by rw [hku]; exact hklt) hd5
    rw [hrun1] at hrun1'
    obtain ⟨hfk, hq'⟩ := EStateM.Result.ok.inj hrun1'
    obtain ⟨-, hqq⟩ := Prod.mk.inj hq'
    rw [← hfk, hku] at hcall
    rw [← hqq] at hpos1
    have hR := cv_clean env hmod st M M1 P k d su c a fk fk0 hklt hcall
    have hO' : Outside P M0 M1 := hO.trans hO1
    have hstep : forIn (List.range' k (n + 1)) fk cvCleanupBody (g, q) =
        forIn (List.range' (k + 1) n) (fk &&& fk0) cvCleanupBody (g, q1) := by
      rw [List.range'_succ, List.forIn_cons]
      show (cvCleanupBody k fk >>= _) (g, q) = _
      simp only [bind, EStateM.bind, cvCleanupBody_run k fk fk0 g q q1 hrun1]
    by_cases hn0 : n = 0
    · subst hn0
      have h10 : k + 1 = 10 := by omega
      rw [if_neg (by omega), h10] at hR
      refine ⟨fk &&& fk0, q1, M1, by rw [hstep]; rfl, by rw [← h10]; exact hq1, hO', hpos1, ?_⟩
      exact RunsI.loop_exit (env := env) (np := 0) (nr := 0) (bt := .empty) (body := Code.cvClean)
        (c := ⟨{ st with mem := M }, cl P fk.toNat k d su c a, []⟩) rfl hR
    · rw [if_pos (by omega)] at hR
      obtain ⟨fk', q', M', hrun', hq', hO'', hpos'', hL⟩ :=
        ih (k + 1) (by omega) (by omega) (fk &&& fk0) q1 M1 hq1 hO' hpos1
      exact ⟨fk', q', M', by rw [hstep]; exact hrun', hq', hO'', hpos'',
        RunsI.loop_again (np := 0) (nr := 0) rfl hR hL⟩

/-- Any 36 bytes hold some position. -/
def decodePos (M : ByteArray) (P : Nat) : PosType where
  hash := UInt32.ofNat (readLE M P 4)
  pileDepth := Vector.ofFn fun i : Fin 10 => M.get! (P + 4 + i)
  pileFlute := Vector.ofFn fun i : Fin 10 => M.get! (P + 14 + i)
  aces := Vector.ofFn fun i : Fin 4 => M.get! (P + 24 + i)
  kings := Vector.ofFn fun i : Fin 4 => M.get! (P + 28 + i)
  usedSpace := M.get! (P + 32)
  freePiles := M.get! (P + 33)
  busyAces := M.get! (P + 34)

theorem decodePos_at (M : ByteArray) (P : Nat) : PosAt M P (decodePos M P) where
  hash := by
    have := readLE_lt M P 4
    simp only [u32, decodePos, UInt32.toNat_ofNat']
    omega
  pileDepth i hi := by simp [u8, readLE_one, decodePos]
  pileFlute i hi := by simp [u8, readLE_one, decodePos]
  aces i hi := by simp [u8, readLE_one, decodePos]
  kings i hi := by simp [u8, readLE_one, decodePos]
  usedSpace := by simp [u8, readLE_one, decodePos]
  freePiles := by simp [u8, readLE_one, decodePos]
  busyAces := by simp [u8, readLE_one, decodePos]

theorem convert_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fConvert - env.module.imports.length]? = some Code.convert.toFunc := by
  rw [hmod]; rfl

theorem convert_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.convert.toFunc.typeIdx]? = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem convert_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fConvert = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

/-- **`convert` refines `convertFromPilesKings`**: the query's 11 bytes at address 0, a
well-formed deal and legal depths; the result is canonical, sits at `P`, and nothing outside the
slot changes. -/
theorem convert_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (pk : Vector UInt8 11) (P : Nat) (p0 : PosType) (hwf : WellFormedLayout g)
    (hpk : ValidDepths pk) (hg : LayoutAt st.mem g) (htab : TablesAt st.mem)
    (hP : arenaAddr ≤ P) (hPs : P + 36 ≤ memBytes) (hin : ∀ j (hj : j < 11), st.mem.get! j = pk[j]) :
    ∃ fk q mem', EStateM.run (convertFromPilesKings pk) (g, p0) = .ok fk (g, q) ∧ IsCanonicalPos g q ∧
      Calls env fConvert [.i32 (BitVec.ofNat 32 P)] st ([.i32 (BitVec.ofNat 32 fk.toNat)], { st with mem := mem' }) ∧
      PosAt mem' P q ∧ Outside P st.mem mem' := by
  have hP' : 2098816 ≤ P := hP
  have hPs' : P + 36 ≤ 2162688 := hPs
  have hs : st.mem.size = 2162688 := hg.size
  have hpiles := pileIdx_of_wf hwf
  -- prologue
  have hpos1 := init_pos (decodePos_at st.mem P) (by omega)
  have hO1 : Outside P st.mem (initMem st.mem P) :=
    ((((Outside.refl P st.mem).set _ ⟨by omega, by omega⟩).set _ ⟨by omega, by omega⟩).set _
      ⟨by omega, by omega⟩).write ⟨le_refl _, by omega⟩
  -- depth loop
  obtain ⟨M2, d2, hO2, hpos2, hD⟩ := depth_loop env st st.mem P 65535 0 0 0 pk (cvInit (decodePos st.mem P))
    hs hP' hPs' htab hin 10 0 (initMem st.mem P) 0 rfl (by omega) hO1 hpos1
  -- suit loop
  obtain ⟨M3, c3, a3, hO3, hpos3, hS⟩ := suit_loop env st st.mem g P 65535 10 d2
    (cvAfterDepths pk (decodePos st.mem P)) hs hP' hPs' hg hpiles 4 0 M2 0 0 rfl (by omega) hO2 hpos2
  rw [cvPrologue_eq g pk _ hpk (cvCountBound g hwf pk hpk)] at hpos3
  -- cleanup loop
  obtain ⟨fk1, q1, M4, hrun1, hq1, hO4, hpos4, hC⟩ := clean_loop env hmod st st.mem g P d2 4 c3 a3 hwf hs hP'
    hPs' hg htab 10 0 rfl (by omega) 0xffff (convertPre g pk) M3 (convertPre_mergedUpTo_zero g pk hwf hpk)
    hO3 hpos3
  have hmerged : SolverInvMerged g q1 := mergedUpTo_ten_iff.mp hq1
  -- drain
  obtain ⟨fk2, q2, hrun2, hcan, -⟩ := drain_canonical g q1 fk1 hwf hmerged
  have hg4 : LayoutAt M4 g :=
    hg.congr hO4.1 fun x _ hx => hO4.2 x (Or.inl (by simp [arenaAddr] at hx; omega))
  obtain ⟨M5, -, -, -, hcallD, hpos5, hO5⟩ := drain_sim env hmod { st with mem := M4 } g q1 P hwf hg4
    (Outside.tables' hO4 htab hP') hpos4 hmerged hP hPs fk1 hrun2
  -- the Lean run
  have hconv : (convertFromPilesKings pk).run (g, p0) = .ok fk2 (g, q2) := by
    show Solver.convertFromPilesKings pk (g, p0) = _
    rw [convert_run_eq g hwf pk p0 hpk (cvCountBound g hwf pk hpk)]
    show (forIn (List.range 10) (0xffff : UInt16) cvCleanupBody >>= fun fk =>
        Lean.Loop.forIn Lean.Loop.mk fk drainBody >>= fun r => pure r) (g, convertPre g pk) = _
    simp only [bind, EStateM.bind, pure, EStateM.pure,
      show List.range 10 = List.range' 0 10 from by rw [List.range_eq_range'], hrun1, hrun2]
  -- the wasm run
  have hbody : Runs env Code.convert.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 P)] ++ Code.convert.toFunc.locals.map ValType.default, []⟩
      (.normal, ⟨{ st with mem := M5 }, cl P fk1.toNat 10 d2 4 c3 a3, [.i32 (BitVec.ofNat 32 fk2.toNat)]⟩) := by
    show Runs env (Code.cvInit ++ [.loop .empty Code.cvDepth, .i32_const (UInt32.ofNat 0), .local_set 4,
        .loop .empty Code.cvSuit, .i32_const (UInt32.ofNat 0), .local_set 2, .loop .empty Code.cvClean,
        .local_get 0, .local_get 1, .call fDrain]) ⟨{ st with mem := st.mem }, cl P 0 0 0 0 0 0, []⟩ _
    refine Runs.append (cv_init env st st.mem P hs hP' hPs') ?_
    refine Runs.cons hD ?_
    simp only [cl]
    iterate 2 hstep
    refine Runs.cons hS ?_
    simp only [cl]
    iterate 2 hstep
    refine Runs.cons hC ?_
    simp only [cl]
    iterate 2 hstep
    refine Runs.cons (RunsI.call (MoveProof.drain_ftype' hmod) hcallD) ?_
    simp only [List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.length_cons, List.length_nil]
    exact Runs.nil _
  refine ⟨fk2, q2, M5, hconv, hcan, Calls.func (by rw [hmod]; decide) (convert_func hmod) (convert_type hmod) hbody,
    hpos5, ?_⟩
  exact hO4.trans hO5

end Seahaven.WebassemblyProof.ConvertProof
