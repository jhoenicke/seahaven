import Seahaven.WebassemblyProof.SolveProof
import Seahaven.InitCard

/-!
# `initcard` refines `Solver.initcard`

The memo table is zero-filled (Lean's `init`), then one store per deal array and card.
-/

namespace Seahaven.WebassemblyProof.InitProof

open Wasm Solver SolverSpec Seahaven.Webassembly Layout Code Asm SlotProof RecProof

/-- The locals of `initcard`: `len i ci suit card`. -/
def il (len i ci suit card : Nat) : List Val :=
  [.i32 (BitVec.ofNat 32 len), .i32 (BitVec.ofNat 32 i), .i32 (BitVec.ofNat 32 ci),
   .i32 (BitVec.ofNat 32 suit), .i32 (BitVec.ofNat 32 card)]

@[wasm_step] theorem ofNat_umod_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a % BitVec.ofNat 32 b = BitVec.ofNat 32 (a % b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le a b) ha)]

/-- The card code for shuffle entry `n`, as the wasm computes it. -/
def cardN (n : Nat) : Nat := (n - 1) / 13 * 16 + (n - 13 * ((n - 1) / 13))

/-- The memory after card `i` (code `c`). -/
def icMem (M : ByteArray) (i c : Nat) : ByteArray :=
  if i < 50 then
    ((M.set! (c + 2098624) (UInt8.ofNat (i % 10))).set! (c + 2098688) (UInt8.ofNat (i / 10))).set!
      (i % 10 * 5 + i / 10 + 2098752) (UInt8.ofNat c)
  else (M.set! (c + 2098624) (UInt8.ofNat (i % 10))).set! (c + 2098688) (UInt8.ofNat (i / 10))

theorem cardN_lt : ∀ n, n < 53 → 1 ≤ n → cardN n < 64 := by decide

theorem ic_card {σ} (env : Env σ) (st : Store σ) (M : ByteArray) (i c s k : Nat) (hs : M.size = 2162688)
    (hi : i < 52) (hc : (M.get! i).toNat ≤ 52) (hc1 : 1 ≤ (M.get! i).toNat) :
    Runs env Code.icCard ⟨{ st with mem := M }, il 52 i c s k, []⟩
      (if i + 1 < 52 then .br 0 else .normal, ⟨{ st with mem := icMem M i (cardN (M.get! i).toNat) },
        il 52 (i + 1) (M.get! i).toNat (((M.get! i).toNat - 1) / 13) (cardN (M.get! i).toNat), []⟩) := by
  have h64 := cardN_lt _ (by omega) hc1
  simp only [Code.icCard, il, asm]
  iterate 24 hstep
  simp only [show ((M.get! i).toNat - 1) / 13 * 16 + ((M.get! i).toNat - 13 * (((M.get! i).toNat - 1) / 13))
    = cardN (M.get! i).toNat from rfl]
  iterate 12 hstep
  by_cases h50 : i < 50
  · simp only [h50, decide_true, if_true]
    refine Runs.if_then (c1 := ?c1) rfl (by decide) ?thn ?rest
    case thn =>
      iterate 11 hstep
      exact Runs.nil _
    iterate 6 hstep
    simp only [icMem, h50, if_true]
    by_cases h : i + 1 < 52
    · simp only [h, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
    · simp only [h, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)
  · have hd : decide (i < 50) = false := by simpa using h50
    simp only [hd, Bool.false_eq_true, if_false]
    refine MoveSim.skip_if ?_
    iterate 6 hstep
    simp only [icMem, h50, if_false]
    by_cases h : i + 1 < 52
    · simp only [h, decide_true, if_true]; exact Runs.br_if_taken rfl (by decide)
    · simp only [h, decide_false, Bool.false_eq_true, if_false]; exact Runs.br_if_not rfl (Runs.nil _)

/-! ## The relation, one store at a time -/

section Relation

variable {m : ByteArray} {g : Globals}

theorem u8_set!_ne' {a b : Nat} {v : UInt8} (h : a ≠ b) : u8 (m.set! a v) b = u8 m b := by
  simp [u8, ByteArray.get!_set!_ne _ _ _ _ h]

theorem u8_set!_same' {a : Nat} {v : UInt8} (h : a < m.size) : u8 (m.set! a v) a = v.toNat := by
  simp [u8, h]

theorem readLE_set!_outside' {a b n : Nat} {v : UInt8} (h : a < b ∨ b + n ≤ a) :
    readLE (m.set! a v) b n = readLE m b n :=
  readLE_congr fun j _ => ByteArray.get!_set!_ne _ _ _ _ (by omega)

theorem GlobalsAt.set_card2pile (hg : GlobalsAt m g) {c : Nat} (hc : c < 64) (v : UInt8) :
    GlobalsAt (m.set! (c + 2098624) v) { g with card2pile := g.card2pile.set c v hc } where
  size := by simpa using hg.size
  pos2card p d hp hd := by
    rw [u8_set!_ne' (by simp only [pos2cardAddr]; omega)]; exact hg.pos2card p d hp hd
  card2pile c' h := by
    simp only [Vector.getElem_set]
    by_cases hcc : c = c'
    · subst hcc
      rw [show card2pileAddr + c = c + 2098624 by simp [card2pileAddr]; omega,
        u8_set!_same' (by have := hg.size; rw [KingSpaceSim.memBytes_eq] at this; omega)]
      simp
    · rw [u8_set!_ne' (by simp only [card2pileAddr]; omega)]; simp [hcc, hg.card2pile c' h]
  card2depth c' h := by
    rw [u8_set!_ne' (by simp only [card2depthAddr]; omega)]; exact hg.card2depth c' h
  hashmap i h := by
    simp only [u16]; rw [readLE_set!_outside' (by simp [hashmapAddr, BIG_HASH_SIZE] at h ⊢; omega)]
    exact hg.hashmap i h

theorem GlobalsAt.set_card2depth (hg : GlobalsAt m g) {c : Nat} (hc : c < 64) (v : UInt8) :
    GlobalsAt (m.set! (c + 2098688) v) { g with card2depth := g.card2depth.set c v hc } where
  size := by simpa using hg.size
  pos2card p d hp hd := by
    rw [u8_set!_ne' (by simp only [pos2cardAddr]; omega)]; exact hg.pos2card p d hp hd
  card2pile c' h := by
    rw [u8_set!_ne' (by simp only [card2pileAddr]; omega)]; exact hg.card2pile c' h
  card2depth c' h := by
    simp only [Vector.getElem_set]
    by_cases hcc : c = c'
    · subst hcc
      rw [show card2depthAddr + c = c + 2098688 by simp [card2depthAddr]; omega,
        u8_set!_same' (by have := hg.size; rw [KingSpaceSim.memBytes_eq] at this; omega)]
      simp
    · rw [u8_set!_ne' (by simp only [card2depthAddr]; omega)]; simp [hcc, hg.card2depth c' h]
  hashmap i h := by
    simp only [u16]; rw [readLE_set!_outside' (by simp [hashmapAddr, BIG_HASH_SIZE] at h ⊢; omega)]
    exact hg.hashmap i h

theorem GlobalsAt.set_pos2card (hg : GlobalsAt m g) {p d : Nat} (hp : p < 10) (hd : d < 5)
    (v : UInt8) :
    GlobalsAt (m.set! (p * 5 + d + 2098752) v)
      { g with pos2card := g.pos2card.set p ((g.pos2card[p]).set d v hd) hp } where
  size := by simpa using hg.size
  pos2card p' d' hp' hd' := by
    simp only [Vector.getElem_set]
    by_cases hpd : p = p' ∧ d = d'
    · obtain ⟨rfl, rfl⟩ := hpd
      rw [show pos2cardAddr + 5 * p + d = p * 5 + d + 2098752 by simp [pos2cardAddr]; omega,
        u8_set!_same' (by have := hg.size; rw [KingSpaceSim.memBytes_eq] at this; omega)]
      simp
    · rw [u8_set!_ne' (by simp only [pos2cardAddr]; omega)]
      by_cases hpp : p = p'
      · subst hpp
        have hdd : d ≠ d' := fun h => hpd ⟨rfl, h⟩
        simp [hdd, hg.pos2card p d' hp hd']
      · simp [hpp, hg.pos2card p' d' hp' hd']
  card2pile c' h := by
    rw [u8_set!_ne' (by simp only [card2pileAddr]; omega)]; exact hg.card2pile c' h
  card2depth c' h := by
    rw [u8_set!_ne' (by simp only [card2depthAddr]; omega)]; exact hg.card2depth c' h
  hashmap i h := by
    simp only [u16]; rw [readLE_set!_outside' (by simp [hashmapAddr, BIG_HASH_SIZE] at h ⊢; omega)]
    exact hg.hashmap i h

theorem readLE_go_zero (m : ByteArray) (a : Nat) :
    ∀ n acc, (∀ k, k < n → m.get! (a + k) = 0) → readLE.go m a n acc = acc * 256 ^ n := by
  intro n
  induction n with
  | zero => intros; simp [readLE.go]
  | succ n ih =>
    intro acc h
    simp only [readLE.go, h n (by omega)]
    rw [ih _ (fun k hk => h k (by omega))]
    simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 256]

/-- Zero-filling the memo table is Lean's `init`. -/
theorem LayoutAt.fill_hashmap (hg : LayoutAt m g) :
    GlobalsAt (fillBytes m 1472 2097152 (UInt8.ofNat 0))
      { g with hashmap := mkVector BIG_HASH_SIZE (UInt16.ofNat 0) } := by
  have hsz := hg.size
  rw [KingSpaceSim.memBytes_eq] at hsz
  have hfill := fun b => fillBytes_get! (m := m) (a := 1472) (n := 2097152) (x := UInt8.ofNat 0)
    b (by omega)
  have hout : ∀ b, 2098624 ≤ b → (fillBytes m 1472 2097152 (UInt8.ofNat 0)).get! b = m.get! b :=
    fun b hb => by rw [hfill]; simp; omega
  refine ⟨⟨by simpa using hg.size, ?_, ?_, ?_⟩, ?_⟩
  · intro p d hp hd
    simp only [u8, readLE_one]; rw [hout _ (by simp only [pos2cardAddr]; omega)]
    simpa [u8] using hg.pos2card p d hp hd
  · intro c h
    simp only [u8, readLE_one]; rw [hout _ (by simp only [card2pileAddr]; omega)]
    simpa [u8] using hg.card2pile c h
  · intro c h
    simp only [u8, readLE_one]; rw [hout _ (by simp only [card2depthAddr]; omega)]
    simpa [u8] using hg.card2depth c h
  · intro i h
    simp only [u16, readLE]
    rw [readLE_go_zero _ _ _ _ (fun k hk => by
      rw [hfill, if_pos (by simp [hashmapAddr, BIG_HASH_SIZE] at h ⊢; omega)]; rfl)]
    simp [mkVector]

end Relation

/-! ## The Lean loop body -/

set_option maxRecDepth 100000 in
theorem card_all : ∀ n, n < 256 → 1 ≤ n → n ≤ 52 →
    (CARD ((UInt8.ofNat n - 1) / 13) (UInt8.ofNat n - 13 * ((UInt8.ofNat n - 1) / 13))).toNat = cardN n := by
  decide

theorem card_toNat {ci : UInt8} (h1 : 1 ≤ ci.toNat) (h2 : ci.toNat ≤ 52) :
    (CARD ((ci - 1) / 13) (ci - 13 * ((ci - 1) / 13))).toNat = cardN ci.toNat := by
  have := card_all ci.toNat ci.toNat_lt h1 h2
  rwa [UInt8.ofNat_toNat] at this

theorem initBody_sim {m : ByteArray} {g : Globals} (hg : GlobalsAt m g)
    (sh : Vector UInt8 52) (k : Nat) (hk : k < 52)
    (h1 : 1 ≤ (sh[k]'hk).toNat) (h2 : (sh[k]'hk).toNat ≤ 52) :
    ∃ g', initBody sh k PUnit.unit g = .ok (ForInStep.yield PUnit.unit) g' ∧
      GlobalsAt (icMem m k (cardN (sh[k]'hk).toNat)) g' := by
  have hc := card_toNat h1 h2
  have hc64 : cardN (sh[k]'hk).toNat < 64 := cardN_lt _ (by omega) h1
  have htu : ∀ x : UInt8, x.toUInt32.toNat = x.toNat := fun _ => rfl
  have hidx : (UInt32.ofNat k).toNat = k := by rw [UInt32.toNat_ofNat']; omega
  have hmod : (UInt32.ofNat (k % 10)).toNat = k % 10 := by rw [UInt32.toNat_ofNat']; omega
  have hdiv : (UInt32.ofNat (k / 10)).toNat = k / 10 := by rw [UInt32.toNat_ofNat']; omega
  have hp : k % 10 < 10 := by omega
  have hcard : CARD ((sh[k]'hk - 1) / 13) (sh[k]'hk - 13 * ((sh[k]'hk - 1) / 13)) =
      UInt8.ofNat (cardN (sh[k]'hk).toNat) := by
    rw [← hc, UInt8.ofNat_toNat]
  have hcN : (UInt8.ofNat (cardN (sh[k]'hk).toNat)).toNat = cardN (sh[k]'hk).toNat := by
    rw [UInt8.toNat_ofNat']; omega
  have hA := GlobalsAt.set_card2pile hg hc64 (UInt8.ofNat (k % 10))
  have hB := GlobalsAt.set_card2depth hA hc64 (UInt8.ofNat (k / 10))
  by_cases h50 : k < 50
  · have hd : k / 10 < 5 := by omega
    have hC := GlobalsAt.set_pos2card hB hp hd (UInt8.ofNat (cardN (sh[k]'hk).toNat))
    refine ⟨_, ?_, by simpa [icMem, h50] using hC⟩
    unfold initBody
    simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, set, EStateM.set,
      pure, EStateM.pure, Vector.getE, Vector.setE, getElem?_pos, hidx, hk, htu, hmod, hdiv,
      hp, hd, dif_pos, if_pos h50, hcard, hcN, hc64]
  · refine ⟨_, ?_, by simpa [icMem, h50] using hB⟩
    unfold initBody
    simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, set, EStateM.set,
      pure, EStateM.pure, Vector.getE, Vector.setE, getElem?_pos, hidx, hk, htu,
      dif_pos, if_neg h50, hcard, hcN, hc64]

theorem icMem_size (m : ByteArray) (k c : Nat) : (icMem m k c).size = m.size := by
  unfold icMem; split <;> simp

theorem icMem_low {m : ByteArray} {k c a : Nat} (hc : c < 64) (ha : a < 2098624 ∨ 2098816 ≤ a) (hk : k < 52) :
    (icMem m k c).get! a = m.get! a := by
  unfold icMem
  split <;> simp (disch := omega) only [ByteArray.get!_set!_ne]

/-- **The deal loop**, forward: Lean's run and the wasm's together. -/
theorem deal_loop {σ} (env : Env σ) (st : Store σ) (sh : Vector UInt8 52) (hdeal : IsDeal sh) :
    ∀ n k, k + n = 52 → 0 < n → ∀ (g : Globals) (M : ByteArray) (c s cd : Nat), GlobalsAt M g →
      (∀ j (hj : j < 52), M.get! j = sh[j]) →
      ∃ (g' : Globals) (M' : ByteArray) (c' s' cd' : Nat),
        forIn (List.range' k n) PUnit.unit (initBody sh) g = .ok PUnit.unit g' ∧ GlobalsAt M' g' ∧
        (∀ a, a < 2098624 ∨ 2098816 ≤ a → M'.get! a = M.get! a) ∧
        RunsI env (.loop .empty Code.icCard) ⟨{ st with mem := M }, il 52 k c s cd, []⟩
          (.normal, ⟨{ st with mem := M' }, il 52 52 c' s' cd', []⟩) := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro k hk hn g M c s cd hg hin
    have hk52 : k < 52 := by omega
    have hs : M.size = 2162688 := by have := hg.size; rwa [KingSpaceSim.memBytes_eq] at this
    obtain ⟨h1, h2⟩ := hdeal.mem k hk52
    have hMk := hin k hk52
    obtain ⟨g1, hb, hg1⟩ := initBody_sim hg sh k hk52 h1 h2
    have hR := ic_card env st M k c s cd hs hk52 (by rw [hMk]; exact h2) (by rw [hMk]; exact h1)
    rw [hMk] at hR
    have hc64 := cardN_lt _ (by omega) h1
    have hlow : ∀ a, a < 2098624 ∨ 2098816 ≤ a → (icMem M k (cardN (sh[k]'hk52).toNat)).get! a = M.get! a :=
      fun a ha => icMem_low hc64 ha hk52
    have hstep : forIn (List.range' k (n + 1)) PUnit.unit (initBody sh) g =
        forIn (List.range' (k + 1) n) PUnit.unit (initBody sh) g1 := by
      rw [List.range'_succ, List.forIn_cons]
      show (initBody sh k PUnit.unit >>= _) g = _
      simp only [bind, EStateM.bind]
      rw [hb]
    by_cases hn0 : n = 0
    · subst hn0
      have h52 : k + 1 = 52 := by omega
      rw [if_neg (by omega), h52] at hR
      refine ⟨g1, _, (sh[k]'hk52).toNat, ((sh[k]'hk52).toNat - 1) / 13, cardN (sh[k]'hk52).toNat,
        by rw [hstep]; rfl, hg1, hlow, ?_⟩
      exact RunsI.loop_exit (env := env) (np := 0) (nr := 0) (bt := .empty) (body := Code.icCard)
        (c := ⟨{ st with mem := M }, il 52 k c s cd, []⟩) rfl hR
    · rw [if_pos (by omega)] at hR
      obtain ⟨g', M', c', s', cd', hrun', hg', hlow', hL⟩ := ih (k + 1) (by omega) (by omega) g1 _ _ _ _ hg1
        (fun j hj => by rw [hlow j (Or.inl (by omega))]; exact hin j hj)
      exact ⟨g', M', c', s', cd', by rw [hstep]; exact hrun', hg',
        fun a ha => (hlow' a ha).trans (hlow a ha), RunsI.loop_again (np := 0) (nr := 0) rfl hR hL⟩

theorem initcard_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fInitcard - env.module.imports.length]? = some Code.initcard.toFunc := by
  rw [hmod]; rfl

theorem initcard_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.initcard.toFunc.typeIdx]? = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem initcard_locals : Code.initcard.toFunc.locals.map ValType.default = [z, z, z, z] := rfl

/-- **`initcard` refines `Solver.initcard`** on a deal (the 52 bytes at address 0). -/
theorem initcard_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (sh : Vector UInt8 52) (hdeal : IsDeal sh) (hg : LayoutAt st.mem g)
    (hin : ∀ j (hj : j < 52), st.mem.get! j = sh[j]) :
    ∃ (g' : Globals) (mem' : ByteArray), (initcard sh).run g = .ok PUnit.unit g' ∧
      Calls env fInitcard [.i32 (BitVec.ofNat 32 52)] st ([.i32 (BitVec.ofNat 32 0)], { st with mem := mem' }) ∧
      GlobalsAt mem' g' ∧
      ∀ a, a < 1472 ∨ 2098816 ≤ a → mem'.get! a = st.mem.get! a := by
  have hs : st.mem.size = 2162688 := by have := hg.size; rwa [KingSpaceSim.memBytes_eq] at this
  have hg0 := LayoutAt.fill_hashmap hg
  have hfill : ∀ a, a < 1472 ∨ 2098624 ≤ a → (fillBytes st.mem 1472 2097152 (UInt8.ofNat 0)).get! a = st.mem.get! a :=
    fun a ha => by rw [fillBytes_get! a (by omega), if_neg (by omega)]
  obtain ⟨g', M', c', s', cd', hrun, hg', hlow, hL⟩ := deal_loop env st sh hdeal 52 0 rfl (by omega) _ _ 0 0 0 hg0
    (fun j hj => by rw [hfill j (Or.inl (by omega))]; exact hin j hj)
  refine ⟨g', M', ?_, ?_, hg', fun a ha => ?_⟩
  · rw [initcard_eq]
    simp only [EStateM.run, bind, EStateM.bind, init, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, pure, EStateM.pure]
    rw [List.range_eq_range']
    rw [hrun]
  · have hbody : Runs env Code.initcard.toFunc.body
        ⟨st, [.i32 (BitVec.ofNat 32 52)] ++ Code.initcard.toFunc.locals.map ValType.default, []⟩
        (.normal, ⟨{ st with mem := M' }, il 52 52 c' s' cd', [.i32 (BitVec.ofNat 32 0)]⟩) := by
      rw [initcard_locals]
      simp only [Code.initcard, FnDef.toFunc, z, asm]
      iterate 3 hstep
      simp only [show decide ((52 : Nat) ≠ 52) = false from rfl, Bool.false_eq_true, if_false]
      refine MoveSim.skip_if ?_
      iterate 3 hstep
      refine Runs.step ?_
      rw [execSimple_fill (by simp [hs, BIG_HASH_SIZE])]
      simp only [BitVec.toNat_ofNat, BIG_HASH_SIZE, Nat.reduceMod, Nat.reduceMul, Nat.reducePow]
      iterate 2 hstep
      refine Runs.cons hL ?_
      simp only [il]
      hstep
      exact Runs.nil _
    exact Calls.func (by rw [hmod]; decide) (initcard_func hmod) (initcard_type hmod) hbody
  · rw [hlow a (by omega), hfill a (by omega)]

/-- A deal of the wrong length is answered with 1 and changes nothing. -/
theorem initcard_badlen {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ) (len : Nat)
    (hlen : len < 2 ^ 32) (h52 : len ≠ 52) :
    Calls env fInitcard [.i32 (BitVec.ofNat 32 len)] st ([.i32 (BitVec.ofNat 32 1)], st) := by
  have hR : Runs env Code.initcard.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 len)] ++ Code.initcard.toFunc.locals.map ValType.default, []⟩
      (.ret, ⟨st, [.i32 (BitVec.ofNat 32 len), z, z, z, z], [.i32 (BitVec.ofNat 32 1)]⟩) := by
    rw [initcard_locals]
    simp only [Code.initcard, FnDef.toFunc, z, asm]
    iterate 3 hstep
    have hd : decide (len ≠ 52) = true := by simpa using h52
    simp only [hd, if_true]
    refine MoveSim.ret_then (v := 1#32) (by decide) ?_
    hstep
    exact Runs.cons_abrupt (RunsI.return_ _) (by simp)
  exact Calls.func (by rw [hmod]; decide) (initcard_func hmod) (initcard_type hmod) hR

end Seahaven.WebassemblyProof.InitProof
