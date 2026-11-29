import Seahaven.Wasm.MidSim
import Seahaven.Wasm.DrainMerge

/-!
# Func 8 drain: the card goes onto the foundation

In the `moveAces` walk of function 8, a card on top of its pile is put on the
foundation: `aces[suit] = card`, then the inlined `SolverRemoveFlute` (depth one
lower, `hash -= pileHashes[pile]`) and the inlined `SolverCleanupPile`.  The hash
is in local 6 (local 1 inside the cleanup); the struct's hash bytes keep the
stale value `H0` for the whole drain.  Main results: `ontop_empty`,
`ontop_nonempty`.

The struct is tracked through its field updates by the `PosAt.set_*` lemmas, so
that the final `PosAt` is built in the same order as the Lean result.
-/

namespace Wasm.DrainStep

open Wasm SolverLayout SolverCode8 CleanupSim DrainMerge Solver SolverSpec

set_option linter.unusedSimpArgs false

/-! ## The struct, field by field -/

theorem u8_set_ne {M : ByteArray} {a b : Nat} {v : UInt8} (h : a ≠ b) :
    u8 (M.set! a v) b = u8 M b := by
  simp [u8, ByteArray.get!_set!_ne _ _ _ _ h]

theorem u8_set_same {M : ByteArray} {a : Nat} {v : UInt8} (h : a < M.size) :
    u8 (M.set! a v) a = v.toNat := by
  simp [u8, ByteArray.get!_set!_same _ _ _ h]

theorem u32_set_out {M : ByteArray} {a b : Nat} {v : UInt8} (h : a < b ∨ b + 4 ≤ a) :
    u32 (M.set! a v) b = u32 M b := by
  simp only [u32]; exact readLE_set!_out h

theorem PosAt.congr {M M' : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G)
    (hc : ∀ a, P ≤ a → a < P + 36 → M'.get! a = M.get! a) : PosAt M' P G where
  hash := by rw [show u32 M' P = u32 M P from readLE_congr fun j hj => hc _ (by omega) (by omega)]; exact h.hash
  pileDepth i hi := by rw [MidSim.u8_congr (hc _ (by omega) (by omega))]; exact h.pileDepth i hi
  pileFlute i hi := by rw [MidSim.u8_congr (hc _ (by omega) (by omega))]; exact h.pileFlute i hi
  aces i hi := by rw [MidSim.u8_congr (hc _ (by omega) (by omega))]; exact h.aces i hi
  kings i hi := by rw [MidSim.u8_congr (hc _ (by omega) (by omega))]; exact h.kings i hi
  usedSpace := by rw [MidSim.u8_congr (hc _ (by omega) (by omega))]; exact h.usedSpace
  freePiles := by rw [MidSim.u8_congr (hc _ (by omega) (by omega))]; exact h.freePiles
  busyAces := by rw [MidSim.u8_congr (hc _ (by omega) (by omega))]; exact h.busyAces

theorem PosAt.set_pileDepth {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 10) (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 4 + i) v) P { G with pileDepth := G.pileDepth.set i v hi } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by
    by_cases hji : j = i
    · subst hji; rw [u8_set_same (by omega)]; simp
    · rw [u8_set_ne (by omega)]; simp [Vector.getElem_set, Ne.symm hji]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_pileFlute {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 10) (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 14 + i) v) P { G with pileFlute := G.pileFlute.set i v hi } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by
    by_cases hji : j = i
    · subst hji; rw [u8_set_same (by omega)]; simp
    · rw [u8_set_ne (by omega)]; simp [Vector.getElem_set, Ne.symm hji]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_aces {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 4) (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 24 + i) v) P { G with aces := G.aces.set i v hi } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by
    by_cases hji : j = i
    · subst hji; rw [u8_set_same (by omega)]; simp
    · rw [u8_set_ne (by omega)]; simp [Vector.getElem_set, Ne.symm hji]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_kings {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 4) (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 28 + i) v) P { G with kings := G.kings.set i v hi } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by
    by_cases hji : j = i
    · subst hji; rw [u8_set_same (by omega)]; simp
    · rw [u8_set_ne (by omega)]; simp [Vector.getElem_set, Ne.symm hji]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_usedSpace {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G)
    (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 32) v) P { G with usedSpace := v } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_same (by omega)]
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_freePiles {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G)
    (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 33) v) P { G with freePiles := v } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_same (by omega)]
  busyAces := by rw [u8_set_ne (by omega)]; exact h.busyAces

theorem PosAt.set_busyAces {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G)
    (v : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (M.set! (P + 34) v) P { G with busyAces := v } where
  hash := by rw [u32_set_out (by omega)]; exact h.hash
  pileDepth j hj := by rw [u8_set_ne (by omega)]; exact h.pileDepth j hj
  pileFlute j hj := by rw [u8_set_ne (by omega)]; exact h.pileFlute j hj
  aces j hj := by rw [u8_set_ne (by omega)]; exact h.aces j hj
  kings j hj := by rw [u8_set_ne (by omega)]; exact h.kings j hj
  usedSpace := by rw [u8_set_ne (by omega)]; exact h.usedSpace
  freePiles := by rw [u8_set_ne (by omega)]; exact h.freePiles
  busyAces := by rw [u8_set_same (by omega)]

/-- The three writes of the lone-king exit, as one update. -/
theorem PosAt.set_king {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 4) (a b k : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt (((M.set! (P + 33) a).set! (P + 32) b).set! (P + 28 + i) k) P
      { G with freePiles := a, usedSpace := b, kings := G.kings.set i k hi } :=
  PosAt.set_kings (PosAt.set_usedSpace (PosAt.set_freePiles h a hsz) b (by simp; omega)) hi k
    (by simp; omega)

/-- The final depth and flute writes, as one update. -/
theorem PosAt.set_df {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 10) (d fl : UInt8) (hsz : P + 36 ≤ M.size) :
    PosAt ((M.set! (P + 4 + i) d).set! (P + 14 + i) fl) P
      { G with pileDepth := G.pileDepth.set i d hi, pileFlute := G.pileFlute.set i fl hi } :=
  PosAt.set_pileFlute (PosAt.set_pileDepth h hi d hsz) hi fl (by simp; omega)

theorem PosAt.get_usedSpace {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) :
    M.get! (P + 32) = G.usedSpace := get!_of_u8 h.usedSpace
theorem PosAt.get_freePiles {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) :
    M.get! (P + 33) = G.freePiles := get!_of_u8 h.freePiles
theorem PosAt.get_busyAces {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) :
    M.get! (P + 34) = G.busyAces := get!_of_u8 h.busyAces
theorem PosAt.get_pileDepth {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 10) : M.get! (P + 4 + i) = G.pileDepth[i] := get!_of_u8 (h.pileDepth i hi)
theorem PosAt.get_aces {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 4) : M.get! (P + 24 + i) = G.aces[i] := get!_of_u8 (h.aces i hi)
theorem PosAt.get_kings {M : ByteArray} {P : Nat} {G : PosType} (h : PosAt M P G) {i : Nat}
    (hi : i < 4) : M.get! (P + 28 + i) = G.kings[i] := get!_of_u8 (h.kings i hi)

/-! ## The locals of the drain -/

/-- The 26 locals of function 8 during the drain.  Fixed: `x0` (the input pointer),
`F` (frame), `F+16`, `F+36`, `F+40`, `F+26`, the forcedKings accumulator `l16`, the
suit `s` and `&aces[s]`, `x23`. -/
def DL (x0 x23 : Val) (F s : Nat) (l1 l3 l5 l6 l7 l8 l9 l10 l11 l12 l14 l16 l17 l18 l19 l20 l25 : Val) :
    List Val :=
  [x0, l1, .i32 (BitVec.ofNat 32 F), l3, .i32 (BitVec.ofNat 32 (F + 16)), l5, l6, l7, l8, l9, l10, l11,
   l12, .i32 (BitVec.ofNat 32 (F + 36)), l14, .i32 (BitVec.ofNat 32 (F + 40)), l16, l17, l18, l19, l20,
   .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 (F + 36 + s)), x23, .i32 (BitVec.ofNat 32 (F + 26)),
   l25]

/-! ## The empty pile -/

/-- **The card was the last one of its pile.**  `removeFlute` empties the pile and
the cleanup only counts the new free pile. -/
theorem ontop_empty {σ} (env : Env σ) (st : Store σ) (g : Globals) (game q : PosType)
    (F c s : Nat) (p32 : UInt32) (H0 : UInt32) (fk17 : UInt16)
    (x0 x5 x16 x23 y1 y7 y10 y11 y12 y14 y20 y25 : Val)
    (htab : TablesAt st.mem) (hpos : PosAt st.mem (F + 12) { game with hash := H0 })
    (hF : 2098800 ≤ F) (hFs : F + 48 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hc : c < 64) (hs : s < 4) (hp10 : p32.toNat < 10)
    (hq : q = removeFlutePre p32 hp10 { game with aces := game.aces.set s (UInt8.ofNat c) hs })
    (hpd : (game.pileDepth[p32.toNat]'hp10).toNat = 1) :
    ∃ fk game1 M', (cleanupPile p32).run (g, q) = .ok fk (g, game1) ∧
      M'.size = st.mem.size ∧ (∀ a, a < F + 16 ∨ F + 48 ≤ a → M'.get! a = st.mem.get! a) ∧
      PosAt M' (F + 12) { game1 with hash := H0 } ∧
      ∃ z1 z3 z5 z7 z9 z10 z11 z12 z14 z18 z19 z20 z25,
        Runs env (onTopStores ++ [.block (.val .i32) cleanupBlk] ++ onTopPost)
          ⟨st, DL x0 x23 F s y1 (.i32 (BitVec.ofNat 32 0)) x5 (.i32 game.hash.toBitVec) y7
            (.i32 (BitVec.ofNat 32 c)) (.i32 (BitVec.ofNat 32 1)) y10 y11 y12 y14 x16
            (.i32 (BitVec.ofNat 32 fk17.toNat)) (.i32 (BitVec.ofNat 32 p32.toNat))
            (.i32 (BitVec.ofNat 32 (F + 16 + p32.toNat))) y20 y25, []⟩
          (.normal, ⟨{ st with mem := M' }, DL x0 x23 F s z1 z3 z5 (.i32 game1.hash.toBitVec) z7
            (.i32 (BitVec.ofNat 32 c)) z9 z10 z11 z12 z14 x16 (.i32 (BitVec.ofNat 32 (fk17 &&& fk).toNat))
            z18 z19 z20 z25, [.i32 0]⟩) := by
  have hv : game.pileDepth[p32.toNat]'hp10 - 1 = UInt8.ofNat 0 := by
    apply UInt8.toNat_inj.1
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, hpd]; decide), hpd]; rfl
  have hqd : q.pileDepth[p32.toNat]'hp10 = 0 := by
    subst hq; simp only [removeFlutePre, Vector.getElem_set_self, hv]; rfl
  have hrun := cleanupPile_empty_eq p32 g q hp10 hqd
  -- the struct after `aces[s] = card` and the depth decrement
  have hq' : { q with hash := H0 } = { { { game with hash := H0 } with
      aces := game.aces.set s (UInt8.ofNat c) hs } with
      pileDepth := game.pileDepth.set p32.toNat (UInt8.ofNat 0) hp10 } := by
    subst hq; simp only [removeFlutePre, hv]
  have hpos1 : PosAt ((st.mem.set! (F + 12 + 24 + s) (UInt8.ofNat c)).set!
      (F + 12 + 4 + p32.toNat) (UInt8.ofNat 0)) (F + 12) { q with hash := H0 } :=
    hq' ▸ PosAt.set_pileDepth (PosAt.set_aces hpos hs (UInt8.ofNat c) (by omega)) hp10 _
      (by simp; omega)
  have hd1 : st.mem.get! (F + 16 + p32.toNat) = 1 := by
    have := PosAt.get_pileDepth hpos hp10
    rw [show F + 12 + 4 + p32.toNat = F + 16 + p32.toNat by omega] at this
    rw [this]; apply UInt8.toNat_inj.1; simpa using hpd
  have hPH : BitVec.ofNat 32 (readLE st.mem (p32.toNat * 4 + 1296) 4) =
      (pileHashes[p32.toNat]'hp10).toBitVec := by
    have := htab.pileHashes p32.toNat hp10
    simp only [u32, pileHashesAddr] at this
    rw [show p32.toNat * 4 + 1296 = 1296 + 4 * p32.toNat by omega, this]; simp
  have hfk : fk17 &&& (0xffff : UInt16) = fk17 := by
    rw [UInt16.and_comm]; exact MidSim.ffff_and fk17
  -- the struct, write by write
  have h1 := PosAt.set_aces hpos hs (UInt8.ofNat c) (by omega)
  rw [show F + 12 + 24 + s = F + 36 + s by omega] at h1
  have h2 := PosAt.set_pileDepth h1 hp10 (UInt8.ofNat (1 - 1)) (by simp; omega)
  rw [show F + 12 + 4 + p32.toNat = F + 16 + p32.toNat by omega] at h2
  have h3 := PosAt.set_freePiles h2 (st.mem.get! (F + 45) + UInt8.ofNat 1) (by simp; omega)
  rw [show F + 12 + 33 = F + 45 by omega] at h3
  have h4 := PosAt.set_pileDepth h3 hp10 (UInt8.ofNat 0) (by simp; omega)
  rw [show F + 12 + 4 + p32.toNat = F + 16 + p32.toNat by omega] at h4
  have h5 := PosAt.set_pileFlute h4 hp10 (UInt8.ofNat 1) (by simp; omega)
  rw [show F + 12 + 14 + p32.toNat = p32.toNat + (F + 26) by omega] at h5
  have hfp : st.mem.get! (F + 45) = game.freePiles := by
    have := PosAt.get_freePiles hpos; rwa [show F + 12 + 33 = F + 45 by omega] at this
  refine ⟨_, _, ((((st.mem.set! (F + 36 + s) (UInt8.ofNat c)).set! (F + 16 + p32.toNat)
      (UInt8.ofNat (1 - 1))).set! (F + 45) (st.mem.get! (F + 45) + UInt8.ofNat 1)).set!
      (F + 16 + p32.toNat) (UInt8.ofNat 0)).set! (p32.toNat + (F + 26)) (UInt8.ofNat 1), hrun, by simp,
    fun a ha => ?_, ?_, .i32 (game.hash.toBitVec - (pileHashes[p32.toNat]'hp10).toBitVec), .i32 1#32, x5,
    .i32 (BitVec.ofNat 32 (1 - 1)), .i32 1#32, .i32 0#32, y11, y12, y14, .i32 (BitVec.ofNat 32 p32.toNat),
    .i32 (BitVec.ofNat 32 (F + 16 + p32.toNat)), .i32 (pileHashes[p32.toNat]'hp10).toBitVec, y25, ?_⟩
  · simp (disch := omega) only [ByteArray.get!_set!_ne]
  · convert h5 using 1
    subst hq
    simp only [removeFlutePre, hfp, Vector.set_set]
    rfl
  · rw [hfk]
    simp only [DL, onTopStores, onTopPost, cleanupBlk, emptyIf, List.cons_append, List.nil_append,
      List.append_assoc]
    iterate 6 wstep
    rw [show (st.mem.get! (F + 16 + p32.toNat)).toNat = 1 by rw [hd1]; rfl]
    iterate 9 wstep
    rw [hPH]
    iterate 3 wstep
    apply Runs.block_head (np := 0) (nr := 1) (by rfl)
    · iterate 5 wstep
      apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl (by decide)
      · iterate 11 wstep
        exact Runs.br_head _
      · rfl
    simp only [afterBlock]
    iterate 10 wstep
    subst hq
    exact Runs.nil _

/-! ## The nonempty pile -/

set_option maxHeartbeats 4000000 in
/-- **The card leaves a nonempty pile.**  `removeFlute`, then the inlined cleanup:
merge, freed loop, `busyAces`, lone king. -/
theorem ontop_nonempty {σ} (env : Env σ) (st : Store σ) (g : Globals) (game q : PosType)
    (F c s cd : Nat) (p32 : UInt32) (H0 : UInt32) (fk17 : UInt16)
    (x0 x5 x16 x23 y1 y7 y10 y11 y12 y14 y20 y25 : Val)
    (hg : LayoutAt st.mem g) (htab : TablesAt st.mem)
    (hpos : PosAt st.mem (F + 12) { game with hash := H0 })
    (hF : 2098800 ≤ F) (hFs : F + 48 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hpiles : ∀ (i : Nat) (h : i < 64), (g.card2pile[i]'h).toNat < 10)
    (hreal : ∀ p dd (hp : p < 10) (hd : dd < 5),
      1 ≤ ((g.pos2card[p]'hp)[dd]'hd).toNat ∧ ((g.pos2card[p]'hp)[dd]'hd).toNat < 64)
    (hc : c < 64) (hs : s < 4) (hp10 : p32.toNat < 10) (hcd1 : 1 ≤ cd) (hcd4 : cd ≤ 5)
    (hq : q = removeFlutePre p32 hp10 { game with aces := game.aces.set s (UInt8.ofNat c) hs })
    (hpd : (game.pileDepth[p32.toNat]'hp10).toNat = cd + 1) :
    ∃ fk game1 M', (cleanupPile p32).run (g, q) = .ok fk (g, game1) ∧
      M'.size = st.mem.size ∧ (∀ a, a < F + 16 ∨ F + 48 ≤ a → M'.get! a = st.mem.get! a) ∧
      PosAt M' (F + 12) { game1 with hash := H0 } ∧
      ∃ z1 z3 z5 z7 z9 z10 z11 z12 z14 z18 z19 z20 z25,
        Runs env (onTopStores ++ [.block (.val .i32) cleanupBlk] ++ onTopPost)
          ⟨st, DL x0 x23 F s y1 (.i32 (BitVec.ofNat 32 cd)) x5 (.i32 game.hash.toBitVec) y7
            (.i32 (BitVec.ofNat 32 c)) (.i32 (BitVec.ofNat 32 (cd + 1))) y10 y11 y12 y14 x16
            (.i32 (BitVec.ofNat 32 fk17.toNat)) (.i32 (BitVec.ofNat 32 p32.toNat))
            (.i32 (BitVec.ofNat 32 (F + 16 + p32.toNat))) y20 y25, []⟩
          (.normal, ⟨{ st with mem := M' }, DL x0 x23 F s z1 z3 z5 (.i32 game1.hash.toBitVec) z7
            (.i32 (BitVec.ofNat 32 c)) z9 z10 z11 z12 z14 x16 (.i32 (BitVec.ofNat 32 (fk17 &&& fk).toNat))
            z18 z19 z20 z25, [.i32 0]⟩) := by
  -- the Lean side
  have hv : game.pileDepth[p32.toNat]'hp10 - 1 = UInt8.ofNat (cd + 1 - 1) := by
    apply UInt8.toNat_inj.1
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, hpd]; simp), hpd,
      UInt8.toNat_ofNat']; simp; omega
  have hqd : q.pileDepth[p32.toNat]'hp10 = UInt8.ofNat cd := by
    subst hq; simp only [removeFlutePre, Vector.getElem_set_self, hv, Nat.add_sub_cancel]
  have hcdN : (UInt8.ofNat cd).toNat = cd := by rw [UInt8.toNat_ofNat']; omega
  generalize hB : (g.pos2card[p32.toNat]'hp10)[cd - 1]'(by omega) = B
  have hBr := hreal p32.toNat (cd - 1) hp10 (by omega)
  rw [hB] at hBr
  obtain ⟨hB1, hB64⟩ := hBr
  have hidx : (q.pileDepth[p32.toNat]'hp10 - 1).toUInt32.toNat < 5 := by
    show (q.pileDepth[p32.toNat]'hp10 - 1).toNat < 5
    rw [hqd, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, hcdN]; simp; omega), hcdN]
    simp; omega
  have hidxE : (q.pileDepth[p32.toNat]'hp10 - 1).toUInt32.toNat = cd - 1 := by
    show (q.pileDepth[p32.toNat]'hp10 - 1).toNat = _
    rw [hqd, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, hcdN]; simp; omega), hcdN]; rfl
  have hs4 : (SUIT B).toUInt32.toNat < 4 := by show (SUIT B).toNat < 4; rw [SUIT_toNat]; omega
  have hprev : (B - 1).toNat < 64 := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; exact hB1)]
    have : (1 : UInt8).toNat = 1 := rfl
    omega
  obtain ⟨m, f, hmg, hmx, hfg, hfx, hrun⟩ := cleanupPile_nonempty_eq p32 g q B
    (pileHashes[p32.toNat]'hp10) hp10 rfl (by rw [hqd, hcdN]; omega) (by rw [hqd, hcdN]; omega) hidx
    (by simp only [hidxE]; exact hB) hs4 hprev hpiles
  simp only [hqd] at hmg hmx hrun
  generalize hph : pileHashes[p32.toNat]'hp10 = ph at hmg hmx hfg hfx hrun
  -- the struct after `aces[s] = card` and the depth decrement
  have hq' : { q with hash := H0 } = { { { game with hash := H0 } with
      aces := game.aces.set s (UInt8.ofNat c) hs } with
      pileDepth := game.pileDepth.set p32.toNat (UInt8.ofNat (cd + 1 - 1)) hp10 } := by
    subst hq; simp only [removeFlutePre, hv]
  have h1 := PosAt.set_aces hpos hs (UInt8.ofNat c) (by omega)
  rw [show F + 12 + 24 + s = F + 36 + s by omega] at h1
  have hpos1 := PosAt.set_pileDepth h1 hp10 (UInt8.ofNat (cd + 1 - 1)) (by simp; omega)
  rw [show F + 12 + 4 + p32.toNat = F + 16 + p32.toNat by omega, ← hq'] at hpos1
  generalize hM1 : (st.mem.set! (F + 36 + s) (UInt8.ofNat c)).set! (F + 16 + p32.toNat)
    (UInt8.ofNat (cd + 1 - 1)) = M1 at hpos1
  have hM1s : M1.size = st.mem.size := by rw [← hM1]; simp
  have hM1f : ∀ a, a < F + 16 ∨ F + 48 ≤ a → M1.get! a = st.mem.get! a := fun a ha => by
    rw [← hM1]; simp (disch := omega) only [ByteArray.get!_set!_ne]
  have hg1 : LayoutAt M1 g := MidSim.LayoutAt.congr hg hM1s (fun a ha => hM1f a (by omega))
  have htab1 : TablesAt M1 := MidSim.TablesAt.congr htab (fun a ha => hM1f a (by omega))
  -- the guards, in wasm terms
  rw [← UInt32.ofNat_toNat (x := p32)] at hmg hmx
  obtain ⟨hm, hgW, hxW⟩ := merge_guards hg1 hp10 ph q (d := UInt8.ofNat cd) (by omega) (by omega)
    hB64 m hmg hmx
  rw [hcdN] at hm hgW hxW
  obtain ⟨hfB, hGW, hfxW⟩ := freed_guards hg1 hpos1 hpiles hB1 hB64
    { q with hash := q.hash - UInt32.ofNat m * ph } (1 + UInt8.ofNat m) rfl rfl f hfg hfx
  have hd1 : (st.mem.get! (F + 16 + p32.toNat)).toNat = cd + 1 := by
    have := PosAt.get_pileDepth hpos hp10
    rw [show F + 12 + 4 + p32.toNat = F + 16 + p32.toNat by omega] at this
    rw [this]; exact hpd
  have hPH : BitVec.ofNat 32 (readLE st.mem (p32.toNat * 4 + 1296) 4) = ph.toBitVec := by
    have := htab.pileHashes p32.toNat hp10
    simp only [u32, pileHashesAddr] at this
    rw [show p32.toNat * 4 + 1296 = 1296 + 4 * p32.toNat by omega, this, hph]; simp
  have hBm : (M1.get! (p32.toNat * 5 + 2098752 + cd - 1)).toNat = B.toNat := by
    have := hg1.pos2card p32.toNat (cd - 1) hp10 (by omega)
    simp only [u8, readLE_one, pos2cardAddr, hB] at this
    rw [← this]; congr 2; omega
  -- the merge block and the freed block
  have hgW' : ∀ i, i < m → (M1.get! (p32.toNat * 5 + 2098752 + (cd - i) - 2)).toNat =
      B.toNat + i + 1 := by
    intro i hi
    rw [show p32.toNat * 5 + 2098752 + (cd - i) - 2 = cd - i + (p32.toNat * 5 + 2098752) - 2 by omega]
    exact hgW i hi
  have hxW' : 1 < cd - m →
      (M1.get! (p32.toNat * 5 + 2098752 + (cd - m) - 2)).toNat ≠ B.toNat + m + 1 := by
    intro h
    rw [show p32.toNat * 5 + 2098752 + (cd - m) - 2 = cd - m + (p32.toNat * 5 + 2098752) - 2 by omega]
    exact hxW h
  obtain ⟨y3, y6, y7m, y12m, hmb⟩ := dmerge_blk env { st with mem := M1 } cd B.toNat
    (p32.toNat * 5 + 2098752) m game.hash.toBitVec ph.toBitVec x0 (.i32 (BitVec.ofNat 32 F))
    (.i32 (BitVec.ofNat 32 (F + 16))) x5 (.i32 (BitVec.ofNat 32 c)) y12 (.i32 (BitVec.ofNat 32 (F + 36)))
    (.i32 (BitVec.ofNat 32 (B.toNat / 16))) (.i32 (BitVec.ofNat 32 (F + 40))) x16
    (.i32 (BitVec.ofNat 32 fk17.toNat)) (.i32 (BitVec.ofNat 32 p32.toNat))
    (.i32 (BitVec.ofNat 32 (F + 16 + p32.toNat))) (.i32 (BitVec.ofNat 32 s))
    (.i32 (BitVec.ofNat 32 (F + 36 + s))) x23 (.i32 (BitVec.ofNat 32 (F + 26))) (by omega)
    (by simp only; rw [hM1s]; omega) (by simp only; rw [hM1s]; exact hsz) hcd1 (by omega) hB64 hm hgW' hxW'
  have hP4 : ∀ x, F + 12 + 4 + x = F + 16 + x := fun x => by omega
  simp only [hP4, show F + 12 + B.toNat / 16 + 24 = F + 36 + B.toNat / 16 by omega] at hGW hfxW
  have hcp1 : ∀ x, x < 64 → (M1.get! (x + 2098624)).toNat < 10 := fun x hx => by
    have := hg1.card2pile x hx
    simp only [u8, readLE_one, card2pileAddr] at this
    rw [show x + 2098624 = 2098624 + x by omega, this]; exact hpiles x hx
  obtain ⟨Mf, y7f, hMfs, hMff, hMfu, hfb⟩ := dfreed_blk env { st with mem := M1 } F (B.toNat / 16)
    B.toNat (M1.get! (F + 36 + B.toNat / 16)).toNat (1 + m) f (M1.get! (F + 44)) x0
    (.i32 (iterSub (game.hash.toBitVec - ph.toBitVec) ph.toBitVec m)) (.i32 (BitVec.ofNat 32 c))
    (.i32 (BitVec.ofNat 32 (B.toNat + m))) (.i32 (BitVec.ofNat 32 (cd - m))) y12m
    (.i32 (BitVec.ofNat 32 (F + 40))) x16 (.i32 (BitVec.ofNat 32 fk17.toNat))
    (.i32 (BitVec.ofNat 32 p32.toNat)) (.i32 (BitVec.ofNat 32 (F + 16 + p32.toNat)))
    (.i32 ph.toBitVec) (.i32 (BitVec.ofNat 32 s)) (.i32 (BitVec.ofNat 32 (F + 36 + s))) x23
    (.i32 (BitVec.ofNat 32 (F + 26))) (.i32 (BitVec.ofNat 32 (p32.toNat * 5 + 2098752))) y3 y6 y7m
    (by omega) (by simp only; rw [hM1s]; omega) (by simp only; rw [hM1s]; exact hsz) (by omega) hB1 hB64
    (by omega) hfB hcp1 rfl rfl hGW hfxW
  simp only at hMfs hMff hMfu hfb
  -- the run up to the `busyAces` update
  have hpre : ∀ r, Runs env (busyIf ++ [.block .empty kingBlk, .local_get 1, .local_set 6, .local_get 5])
      ⟨{ st with mem := Mf }, DL x0 x23 F s
        (.i32 (iterSub (game.hash.toBitVec - ph.toBitVec) ph.toBitVec m))
        (.i32 (BitVec.ofNat 32 (B.toNat - 1 - f))) (.i32 (BitVec.ofNat 32 (1 + m + f)))
        (.i32 (BitVec.ofNat 32 (M1.get! (F + 36 + B.toNat / 16)).toNat)) y7f (.i32 (BitVec.ofNat 32 c))
        (.i32 (BitVec.ofNat 32 (B.toNat + m))) (.i32 (BitVec.ofNat 32 (cd - m)))
        (.i32 (BitVec.ofNat 32 (F + 36 + B.toNat / 16))) y12m (.i32 (BitVec.ofNat 32 (B.toNat / 16))) x16
        (.i32 (BitVec.ofNat 32 fk17.toNat)) (.i32 (BitVec.ofNat 32 p32.toNat))
        (.i32 (BitVec.ofNat 32 (F + 16 + p32.toNat))) (.i32 ph.toBitVec)
        (.i32 (BitVec.ofNat 32 (p32.toNat * 5 + 2098752))), []⟩ r →
      Runs env cleanupBlk
      ⟨{ st with mem := M1 }, DL x0 x23 F s (.i32 (game.hash.toBitVec - ph.toBitVec))
        (.i32 (BitVec.ofNat 32 (cd + 1 - 1))) x5 (.i32 game.hash.toBitVec)
        (.i32 (BitVec.ofNat 32 (cd + 1 - 1))) (.i32 (BitVec.ofNat 32 c)) (.i32 (BitVec.ofNat 32 (cd + 1)))
        y10 y11 y12 y14 x16 (.i32 (BitVec.ofNat 32 fk17.toNat)) (.i32 (BitVec.ofNat 32 p32.toNat))
        (.i32 (BitVec.ofNat 32 (F + 16 + p32.toNat))) (.i32 ph.toBitVec) y25, []⟩ r := by
    intro r hr
    simp only [DL, cleanupBlk, emptyIf, mergeSetup, cleanupTail, List.cons_append, List.nil_append,
      List.append_assoc] at hr ⊢
    simp only [Nat.add_sub_cancel]
    iterate 5 wstep
    have hz : (BitVec.ofNat 32 cd == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hz, Bool.false_eq_true, if_false]
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
    simp only [afterBlock]
    iterate 12 wstep
    rw [hBm]
    iterate 6 wstep
    apply hmb
    apply hfb
    exact hr
  -- the `busyAces` update
  generalize ha0 : (M1.get! (F + 36 + B.toNat / 16)).toNat = a0 at hpre
  have hMfc : ∀ a, a ≠ F + 44 → Mf.get! a = M1.get! a := hMff
  generalize hM3 : (if B.toNat - 1 - f = a0 then Mf.set! (F + 46) (busyVal (Mf.get! (F + 46)) (B.toNat / 16))
    else Mf) = M3
  have hbusyRun : ∀ r, Runs env [.block .empty kingBlk, .local_get 1, .local_set 6, .local_get 5]
      ⟨{ st with mem := M3 }, DL x0 x23 F s
        (.i32 (iterSub (game.hash.toBitVec - ph.toBitVec) ph.toBitVec m))
        (.i32 (BitVec.ofNat 32 (B.toNat - 1 - f))) (.i32 (BitVec.ofNat 32 (1 + m + f)))
        (.i32 (BitVec.ofNat 32 a0)) y7f (.i32 (BitVec.ofNat 32 c))
        (.i32 (BitVec.ofNat 32 (B.toNat + m))) (.i32 (BitVec.ofNat 32 (cd - m)))
        (.i32 (BitVec.ofNat 32 (F + 36 + B.toNat / 16))) y12m (.i32 (BitVec.ofNat 32 (B.toNat / 16))) x16
        (.i32 (BitVec.ofNat 32 fk17.toNat)) (.i32 (BitVec.ofNat 32 p32.toNat))
        (.i32 (BitVec.ofNat 32 (F + 16 + p32.toNat))) (.i32 ph.toBitVec)
        (.i32 (BitVec.ofNat 32 (p32.toNat * 5 + 2098752))), []⟩ r →
      Runs env (busyIf ++ [.block .empty kingBlk, .local_get 1, .local_set 6, .local_get 5])
      ⟨{ st with mem := Mf }, DL x0 x23 F s
        (.i32 (iterSub (game.hash.toBitVec - ph.toBitVec) ph.toBitVec m))
        (.i32 (BitVec.ofNat 32 (B.toNat - 1 - f))) (.i32 (BitVec.ofNat 32 (1 + m + f)))
        (.i32 (BitVec.ofNat 32 a0)) y7f (.i32 (BitVec.ofNat 32 c))
        (.i32 (BitVec.ofNat 32 (B.toNat + m))) (.i32 (BitVec.ofNat 32 (cd - m)))
        (.i32 (BitVec.ofNat 32 (F + 36 + B.toNat / 16))) y12m (.i32 (BitVec.ofNat 32 (B.toNat / 16))) x16
        (.i32 (BitVec.ofNat 32 fk17.toNat)) (.i32 (BitVec.ofNat 32 p32.toNat))
        (.i32 (BitVec.ofNat 32 (F + 16 + p32.toNat))) (.i32 ph.toBitVec)
        (.i32 (BitVec.ofNat 32 (p32.toNat * 5 + 2098752))), []⟩ r := by
    intro r hr
    have ha256 : a0 < 256 := ha0 ▸ (M1.get! _).toNat_lt
    simp only [DL, busyIf, List.cons_append, List.nil_append] at hr ⊢
    iterate 3 wstep
    by_cases hbusy : B.toNat - 1 - f = a0
    · rw [if_pos hbusy] at hM3
      subst hM3
      simp only [show decide (B.toNat - 1 - f = a0) = true from decide_eq_true hbusy, if_true]
      apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl (by decide)
      · iterate 8 wstep
        exact Runs.nil _
      simp only [afterBlock]
      unfold busyVal at hr
      exact hr
    · rw [if_neg hbusy] at hM3
      subst hM3
      simp only [show decide (B.toNat - 1 - f = a0) = false from decide_eq_false hbusy,
        Bool.false_eq_true, if_false]
      apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) rfl (Runs.nil _)
      simp only [afterBlock]
      exact hr
  have hM3s : M3.size = st.mem.size := by
    rw [← hM3]; split <;> simp [hMfs, hM1s]
  have hM3f : ∀ a, a ≠ F + 46 → a ≠ F + 44 → M3.get! a = M1.get! a := fun a h1 h2 => by
    rw [← hM3]; split
    · rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm h1), hMfc a h2]
    · exact hMfc a h2
  -- Lean values in the memory
  have hs16 : (SUIT B).toUInt32.toNat = B.toNat / 16 := SUIT_toNat B
  have hacesM1 : M1.get! (F + 36 + B.toNat / 16) = q.aces[B.toNat / 16]'(by omega) := by
    have := PosAt.get_aces hpos1 (i := B.toNat / 16) (by omega)
    rwa [show F + 12 + 24 + B.toNat / 16 = F + 36 + B.toNat / 16 by omega] at this
  have hu1 : M1.get! (F + 44) = q.usedSpace := by
    have := PosAt.get_usedSpace hpos1; rwa [show F + 12 + 32 = F + 44 by omega] at this
  have hb1 : M1.get! (F + 46) = q.busyAces := by
    have := PosAt.get_busyAces hpos1; rwa [show F + 12 + 34 = F + 46 by omega] at this
  have hprevN : (B - 1 - UInt8.ofNat f).toNat = B.toNat - 1 - f := by
    have h1 : (B - 1).toNat = B.toNat - 1 := by
      have := u8_sub_ofNat B (i := 1) hB1; simpa using this
    rw [u8_sub_ofNat _ (by omega), h1]
  have hbusyIff : ((q.aces[(SUIT B).toUInt32.toNat]'hs4 == B - 1 - UInt8.ofNat f) = true) ↔
      B.toNat - 1 - f = a0 := by
    rw [← ha0, hacesM1, beq_iff_eq, ← UInt8.toNat_inj, hprevN]; simp only [hs16]; omega
  have hbusyVal : busyVal (Mf.get! (F + 46)) (B.toNat / 16) = q.busyAces ||| 1 <<< SUIT B := by
    have hsu : SUIT B = UInt8.ofNat (B.toNat / 16) := by
      apply UInt8.toNat_inj.1; rw [SUIT_toNat, UInt8.toNat_ofNat']; omega
    rw [hMfc _ (by omega), hb1, hsu]
    have := busyVal_all q.busyAces.toNat q.busyAces.toNat_lt (B.toNat / 16) (by omega)
    rwa [UInt8.ofNat_toNat] at this
  -- the struct after the freed loop
  have hpos2 : PosAt Mf (F + 12) { { q with hash := H0 } with usedSpace := q.usedSpace - UInt8.ofNat f } := by
    refine PosAt.congr (PosAt.set_usedSpace hpos1 (q.usedSpace - UInt8.ofNat f) (by rw [hM1s]; omega))
      (fun a _ _ => ?_)
    by_cases ha : a = F + 12 + 32
    · subst ha
      rw [ByteArray.get!_set!_same _ _ _ (by omega), show F + 12 + 32 = F + 44 by omega, hMfu, hu1]
    · rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm ha), hMfc a (by omega)]
  have hhash : iterSub (game.hash.toBitVec - ph.toBitVec) ph.toBitVec m =
      (q.hash - UInt32.ofNat m * ph).toBitVec := by
    rw [show game.hash.toBitVec - ph.toBitVec = q.hash.toBitVec by subst hq; simp [removeFlutePre, hph],
      iterSub_eq]
  have hdv : UInt8.ofNat cd - UInt8.ofNat m = UInt8.ofNat (cd - m) := by
    apply UInt8.toNat_inj.1; rw [u8_sub_ofNat _ (by rw [hcdN]; omega), hcdN, UInt8.toNat_ofNat']; omega
  have hfv : 1 + UInt8.ofNat m + UInt8.ofNat f = UInt8.ofNat (1 + m + f) := by
    apply UInt8.toNat_inj.1
    have h1 : (1 : UInt8).toNat = 1 := rfl
    rw [UInt8.toNat_ofNat', u8_add_ofNat _ (by rw [u8_add_ofNat _ (by rw [h1]; omega), h1]; omega),
      u8_add_ofNat _ (by rw [h1]; omega), h1]
    omega
  have hfk : fk17 &&& (0xffff : UInt16) = fk17 := by
    rw [UInt16.and_comm]; exact MidSim.ffff_and fk17
  by_cases hking : cd - m = 1 ∧ (B.toNat + m) % 16 = 13
  · obtain ⟨hk1, hk2⟩ := hking
    have hkL : (UInt8.ofNat cd - UInt8.ofNat m == 1 && VALUE (B + UInt8.ofNat m) == 13) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ← UInt8.toNat_inj, ← UInt8.toNat_inj, hdv,
        VALUE_toNat, u8_add_ofNat _ (by omega), UInt8.toNat_ofNat']
      exact ⟨by simp; omega, by simpa using hk2⟩
    simp only [cleanupRunResult, hkL, if_true] at hrun
    -- the memory before the lone-king writes
    have hM3fp : M3.get! (F + 45) = q.freePiles := by
      rw [hM3f _ (by omega) (by omega)]
      have := PosAt.get_freePiles hpos1; rwa [show F + 12 + 33 = F + 45 by omega] at this
    have hM3us : M3.get! (F + 44) = q.usedSpace - UInt8.ofNat f := by
      rw [← hM3]; split
      · rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), hMfu, hu1]
      · rw [hMfu, hu1]
    have hke : F + 12 + 28 + (SUIT B).toUInt32.toNat = B.toNat / 16 + (F + 40) := by rw [hs16]; omega
    have hM3k : M3.get! (B.toNat / 16 + (F + 40)) = q.kings[(SUIT B).toUInt32.toNat]'hs4 := by
      rw [hM3f _ (by omega) (by omega)]
      have := PosAt.get_kings hpos1 hs4; rwa [hke] at this
    have hkm : readLE M3 (B.toNat / 16 * 2 + 1336) 2 = (kingOnPileMap[(SUIT B).toUInt32.toNat]'hs4).toNat := by
      have e1 : readLE M3 (B.toNat / 16 * 2 + 1336) 2 = readLE st.mem (B.toNat / 16 * 2 + 1336) 2 :=
        readLE_congr (fun j hj => by rw [hM3f _ (by omega) (by omega), hM1f _ (by omega)])
      rw [e1]
      have := htab.kingOnPileMap (B.toNat / 16) (by omega)
      simp only [u16, kingOnPileMapAddr] at this
      rw [show B.toNat / 16 * 2 + 1336 = 1336 + 2 * (B.toNat / 16) by omega, this]
      simp only [hs16]
    have hfkK : fk17 &&& ((0xffff : UInt16) &&& kingOnPileMap[(SUIT B).toUInt32.toNat]'hs4) =
        kingOnPileMap[(SUIT B).toUInt32.toNat]'hs4 &&& fk17 := by
      rw [MidSim.ffff_and, UInt16.and_comm]
    refine ⟨_, _, ((((M3.set! (F + 45) (M3.get! (F + 45) + UInt8.ofNat 1)).set! (F + 44)
          (M3.get! (F + 44) + UInt8.ofNat (1 + m + f))).set! (B.toNat / 16 + (F + 40))
          (M3.get! (B.toNat / 16 + (F + 40)) - UInt8.ofNat (1 + m + f))).set!
          (F + 16 + p32.toNat) (UInt8.ofNat 0)).set! (p32.toNat + (F + 26)) (UInt8.ofNat 1), hrun,
      by simp [hM3s], fun a ha => ?_, ?_,
      .i32 (iterSub (game.hash.toBitVec - ph.toBitVec) ph.toBitVec m), .i32 1#32,
      .i32 (BitVec.ofNat 32 (1 + m + f)), y7f, .i32 (BitVec.ofNat 32 (B.toNat / 16 + (F + 40))), .i32 0#32,
      .i32 (BitVec.ofNat 32 (F + 36 + B.toNat / 16)), y12m,
      .i32 (BitVec.ofNat 32 (B.toNat / 16)), .i32 (BitVec.ofNat 32 p32.toNat),
      .i32 (BitVec.ofNat 32 (F + 16 + p32.toNat)), .i32 ph.toBitVec,
      .i32 (BitVec.ofNat 32 (p32.toNat * 5 + 2098752)), ?_⟩
    · simp (disch := omega) only [ByteArray.get!_set!_ne]
      rw [hM3f a (by omega) (by omega), hM1f a ha]
    · rw [hM3fp, hM3us, hM3k, hfv]
      by_cases hbL : (q.aces[(SUIT B).toUInt32.toNat]'hs4 == B - 1 - UInt8.ofNat f) = true
      · simp only [hbL, if_true]
        rw [if_pos (hbusyIff.1 hbL)] at hM3
        subst hM3
        have h3 := PosAt.set_busyAces hpos2 (busyVal (Mf.get! (F + 46)) (B.toNat / 16))
          (by rw [hMfs, hM1s]; omega)
        rw [show F + 12 + 34 = F + 46 by omega] at h3
        have h6 := PosAt.set_king h3 hs4 (q.freePiles + UInt8.ofNat 1)
          (q.usedSpace - UInt8.ofNat f + UInt8.ofNat (1 + m + f))
          (q.kings[(SUIT B).toUInt32.toNat]'hs4 - UInt8.ofNat (1 + m + f)) (by simp [hMfs, hM1s]; omega)
        have h8 := PosAt.set_df h6 hp10 (UInt8.ofNat 0) (UInt8.ofNat 1) (by simp [hMfs, hM1s]; omega)
        rw [show F + 12 + 33 = F + 45 by omega, show F + 12 + 32 = F + 44 by omega, hke,
          show F + 12 + 4 + p32.toNat = F + 16 + p32.toNat by omega,
          show F + 12 + 14 + p32.toNat = p32.toNat + (F + 26) by omega, hbusyVal] at h8
        rw [hbusyVal]
        exact h8
      · simp only [hbL, Bool.false_eq_true, if_false]
        rw [if_neg (fun h => hbL (hbusyIff.2 h))] at hM3
        subst hM3
        have h6 := PosAt.set_king hpos2 hs4 (q.freePiles + UInt8.ofNat 1)
          (q.usedSpace - UInt8.ofNat f + UInt8.ofNat (1 + m + f))
          (q.kings[(SUIT B).toUInt32.toNat]'hs4 - UInt8.ofNat (1 + m + f)) (by simp [hMfs, hM1s]; omega)
        have h8 := PosAt.set_df h6 hp10 (UInt8.ofNat 0) (UInt8.ofNat 1) (by simp [hMfs, hM1s]; omega)
        rw [show F + 12 + 33 = F + 45 by omega, show F + 12 + 32 = F + 44 by omega, hke,
          show F + 12 + 4 + p32.toNat = F + 16 + p32.toNat by omega,
          show F + 12 + 14 + p32.toNat = p32.toNat + (F + 26) by omega] at h8
        exact h8
    · have hh : ∀ (b : Bool) (G1 G2 : PosType), G1.hash = q.hash - UInt32.ofNat m * ph →
          G2.hash = q.hash - UInt32.ofNat m * ph →
          (if b = true then G1 else G2).hash = q.hash - UInt32.ofNat m * ph := by
        intro b G1 G2 h1 h2; split <;> assumption
      rw [hh _ _ _ rfl rfl, show (q.hash - UInt32.ofNat m * ph - ph).toBitVec =
        (q.hash - UInt32.ofNat m * ph).toBitVec - ph.toBitVec from rfl, ← hhash, hfkK, ← MidSim.and16, ← hkm]
      simp only [DL, onTopStores, onTopPost, List.cons_append, List.nil_append, List.append_assoc]
      iterate 6 wstep
      rw [hd1]
      iterate 9 wstep
      rw [hPH]
      iterate 3 wstep
      rw [hM1]
      apply Runs.block_head (np := 0) (nr := 1) (by rfl)
      · apply hpre
        apply hbusyRun
        simp only [DL]
        apply Runs.block_head (np := 0) (nr := 0) (by rfl)
        · simp only [kingBlk]
          iterate 3 wstep
          simp only [hk1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
          apply Runs.br_if_not (s := []) rfl
          iterate 7 wstep
          simp only [hk2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
          apply Runs.br_if_not (s := []) rfl
          iterate 35 wstep
          exact Runs.br_head _
        · rfl
      · simp only [afterBlock]
        iterate 10 wstep
        exact Runs.nil _
  · -- no lone king
    have hkL : (UInt8.ofNat cd - UInt8.ofNat m == 1 && VALUE (B + UInt8.ofNat m) == 13) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hk1 : cd - m = 1
      · right
        rw [beq_eq_false_iff_ne]; intro h; apply hking; refine ⟨hk1, ?_⟩
        have := congrArg UInt8.toNat h
        rw [VALUE_toNat, u8_add_ofNat _ (by omega)] at this
        simpa using this
      · left
        rw [beq_eq_false_iff_ne, hdv]; intro h; apply hk1
        have := congrArg UInt8.toNat h; rw [UInt8.toNat_ofNat'] at this; simp at this; omega
    simp only [cleanupRunResult, hkL, Bool.false_eq_true, if_false] at hrun
    refine ⟨_, _, (M3.set! (F + 16 + p32.toNat) (UInt8.ofNat (cd - m))).set! (p32.toNat + (F + 26))
        (UInt8.ofNat (1 + m + f)), hrun, by simp [hM3s], fun a ha => ?_, ?_,
      .i32 (iterSub (game.hash.toBitVec - ph.toBitVec) ph.toBitVec m), .i32 (BitVec.ofNat 32 (1 + m + f)),
      .i32 (BitVec.ofNat 32 (1 + m + f)), y7f, .i32 (BitVec.ofNat 32 (B.toNat + m)),
      .i32 (BitVec.ofNat 32 (cd - m)), .i32 (BitVec.ofNat 32 (F + 36 + B.toNat / 16)), y12m,
      .i32 (BitVec.ofNat 32 (B.toNat / 16)), .i32 (BitVec.ofNat 32 p32.toNat),
      .i32 (BitVec.ofNat 32 (F + 16 + p32.toNat)), .i32 ph.toBitVec,
      .i32 (BitVec.ofNat 32 (p32.toNat * 5 + 2098752)), ?_⟩
    · rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), ByteArray.get!_set!_ne _ _ _ _ (by omega),
        hM3f a (by omega) (by omega), hM1f a ha]
    · by_cases hbL : (q.aces[(SUIT B).toUInt32.toNat]'hs4 == B - 1 - UInt8.ofNat f) = true
      · simp only [hbL, if_true]
        rw [if_pos (hbusyIff.1 hbL)] at hM3
        subst hM3
        have h3 := PosAt.set_busyAces hpos2 (busyVal (Mf.get! (F + 46)) (B.toNat / 16))
          (by rw [hMfs, hM1s]; omega)
        rw [show F + 12 + 34 = F + 46 by omega] at h3
        have h4 := PosAt.set_pileDepth h3 hp10 (UInt8.ofNat (cd - m)) (by simp [hMfs, hM1s]; omega)
        rw [show F + 12 + 4 + p32.toNat = F + 16 + p32.toNat by omega] at h4
        have h5 := PosAt.set_pileFlute h4 hp10 (UInt8.ofNat (1 + m + f)) (by simp [hMfs, hM1s]; omega)
        rw [show F + 12 + 14 + p32.toNat = p32.toNat + (F + 26) by omega, hbusyVal] at h5
        rw [hdv, hfv, hbusyVal]
        exact h5
      · simp only [hbL, Bool.false_eq_true, if_false]
        rw [if_neg (fun h => hbL (hbusyIff.2 h))] at hM3
        subst hM3
        have h4 := PosAt.set_pileDepth hpos2 hp10 (UInt8.ofNat (cd - m)) (by simp [hMfs, hM1s]; omega)
        rw [show F + 12 + 4 + p32.toNat = F + 16 + p32.toNat by omega] at h4
        have h5 := PosAt.set_pileFlute h4 hp10 (UInt8.ofNat (1 + m + f)) (by simp [hMfs, hM1s]; omega)
        rw [show F + 12 + 14 + p32.toNat = p32.toNat + (F + 26) by omega] at h5
        rw [hdv, hfv]
        exact h5
    · have hh : ∀ (b : Bool) (G1 G2 : PosType), G1.hash = q.hash - UInt32.ofNat m * ph →
          G2.hash = q.hash - UInt32.ofNat m * ph →
          (if b = true then G1 else G2).hash = q.hash - UInt32.ofNat m * ph := by
        intro b G1 G2 h1 h2; split <;> assumption
      rw [hh _ _ _ rfl rfl, ← hhash, hfk]
      simp only [DL, onTopStores, onTopPost, List.cons_append, List.nil_append, List.append_assoc]
      iterate 6 wstep
      rw [hd1]
      iterate 9 wstep
      rw [hPH]
      iterate 3 wstep
      rw [hM1]
      by_cases hk1 : cd - m = 1
      · have hk2 : (B.toNat + m) % 16 ≠ 13 := fun h => hking ⟨hk1, h⟩
        apply Runs.block_head (np := 0) (nr := 1) (by rfl)
        · apply hpre
          apply hbusyRun
          simp only [DL]
          apply Runs.block_head (np := 0) (nr := 0) (by rfl)
          · simp only [kingBlk]
            iterate 3 wstep
            simp only [hk1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
            apply Runs.br_if_not (s := []) rfl
            iterate 7 wstep
            simp only [show decide ((B.toNat + m) % 16 ≠ 13) = true from decide_eq_true hk2, if_true]
            exact Runs.br_if_taken (v := 1) (s := []) rfl (by decide)
          · simp only [afterBlock]
            iterate 3 wstep
            exact Runs.nil _
        · simp only [afterBlock]
          iterate 10 wstep
          rw [hk1]
          exact Runs.nil _
      · apply Runs.block_head (np := 0) (nr := 1) (by rfl)
        · apply hpre
          apply hbusyRun
          simp only [DL]
          apply Runs.block_head (np := 0) (nr := 0) (by rfl)
          · simp only [kingBlk]
            iterate 3 wstep
            simp only [show decide (cd - m ≠ 1) = true from decide_eq_true hk1, if_true]
            exact Runs.br_if_taken (v := 1) (s := []) rfl (by decide)
          · simp only [afterBlock]
            iterate 3 wstep
            exact Runs.nil _
        · simp only [afterBlock]
          iterate 10 wstep
          exact Runs.nil _

end Wasm.DrainStep
