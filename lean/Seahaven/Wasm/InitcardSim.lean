import Wasm.Step
import Seahaven.Wasm.SolverCode
import Seahaven.Wasm.SolverLayout

/-!
# The wasm `initcard` refines `Solver.initcard`

Function 9 of `static/solver.wasm` (the export `e`) is the compiled
`initcard`.  `initcard_sim` shows: on a deal with entries in `1…52` placed in
the heap at `e`, the Lean model succeeds, the wasm function returns, and the
solver's globals in the wasm memory hold the Lean model's resulting globals.

The proof runs the two loops in lockstep (`loop_sim`): one iteration of the
wasm loop body (`body_runs`, symbolic execution with `wstep`) against one
iteration of the Lean `for` loop (`initBody_sim`), with `GlobalsAt` as the
invariant.
-/

namespace Wasm.InitcardSim

open Wasm SolverLayout Solver

/-! ## The code -/

def loopBody : List Instr :=
  match SolverCode.func9.body with
  | [_, _, _, _, _, _, .loop _ b] => b
  | _ => []

def prologue : List Instr :=
  [.i32_const 0, .local_set 1, .i32_const 1472, .i32_const 0, .i32_const 2097152, .memory_fill]

theorem func9_body : SolverCode.func9.body = prologue ++ [.loop .empty loopBody] := rfl

/-! ## Arithmetic facts about the loop body -/

/-- The card code computed from the shuffle entry `n` (suit·16 + value). -/
def cardOf (n : Nat) : Nat := n + 3 * ((n - 1) / 13)

/-- The wasm's card computation, as `wstep` leaves it. -/
def cardExpr (n : Nat) : BitVec 32 :=
  ((BitVec.ofNat 32 (n - 1)).sdiv 13#32 &&& 65535#32) * 4294967283#32 + BitVec.ofNat 32 n +
    ((BitVec.ofNat 32 (n - 1)).sdiv 13#32 &&& 65535#32) <<< 4

set_option maxRecDepth 100000 in
theorem cardExpr_all : ∀ n, n < 53 → 1 ≤ n → cardExpr n = BitVec.ofNat 32 (cardOf n) := by
  decide

@[wasm_step] theorem binop_div_s13 (a : BitVec 32) :
    Num.binop .div_s a 13#32 = some (a.sdiv 13#32) := by
  simp [Num.binop]

/-- What one iteration does to memory. -/
def memStep (m : ByteArray) (k : Nat) (ci : UInt8) : ByteArray :=
  let c := cardOf ci.toNat
  let m2 := (m.set! (c + 2098624) (UInt8.ofNat (k % 10))).set! (c + 2098688) (UInt8.ofNat (k / 10))
  if k ≤ 49 then m2.set! (k % 10 * 5 + k / 10 + 2098752) (UInt8.ofNat c) else m2

/-! ## One iteration of the wasm loop -/

theorem body_runs {σ} (env : Env σ) (st : Store σ) (e l2 l3 l4 : BitVec 32) (k : Nat) (ci : UInt8)
    (hs : 2164848 ≤ st.mem.size) (hs2 : st.mem.size < 4294967296) (he : e.toNat + 52 ≤ st.mem.size)
    (hk : k < 52) (hbyte : st.mem.get! (e.toNat + k) = ci) (hci1 : 1 ≤ ci.toNat)
    (hci2 : ci.toNat ≤ 52) :
    Runs env loopBody ⟨st, [.i32 e, .i32 (BitVec.ofNat 32 k), .i32 l2, .i32 l3, .i32 l4], []⟩
      (if k + 1 = 52 then .normal else .br 0,
       ⟨{ st with mem := memStep st.mem k ci },
        [.i32 e, .i32 (BitVec.ofNat 32 (k + 1)), .i32 (BitVec.ofNat 32 (cardOf ci.toNat)),
         .i32 (BitVec.ofNat 32 (k / 10)), .i32 (BitVec.ofNat 32 (k % 10))], []⟩) := by
  simp only [loopBody, SolverCode.func9]
  wstep; wstep; wstep; wstep
  simp only [hbyte]
  iterate 17 wstep
  rw [show ((BitVec.ofNat 32 (ci.toNat - 1)).sdiv 13#32 &&& 65535#32) * 4294967283#32 +
      BitVec.ofNat 32 ci.toNat + ((BitVec.ofNat 32 (ci.toNat - 1)).sdiv 13#32 &&& 65535#32) <<< 4
      = cardExpr ci.toNat from rfl, cardExpr_all _ (by omega) hci1]
  have hc64 : cardOf ci.toNat < 64 := by unfold cardOf; omega
  iterate 22 wstep
  have hflip : (if k + 1 = 52 then Signal.normal else Signal.br 0) =
      (if decide (k + 1 ≠ 52) = true then .br 0 else .normal) := by
    by_cases h : k + 1 = 52 <;> simp [h]
  by_cases h49 : k ≤ 49
  · simp only [h49, decide_true, if_true]
    refine Runs.if_then (c1 := ?c1) rfl (by decide) ?thn ?rest
    case thn =>
      iterate 9 wstep
      exact Runs.nil _
    case rest =>
      iterate 6 wstep
      simp only [memStep, h49, if_true, hflip]
      exact Runs.br_if_bool rfl
  · simp only [h49, decide_false, Bool.false_eq_true, if_false]
    refine Runs.if_else rfl (Runs.nil _) ?_
    iterate 6 wstep
    simp only [memStep, h49, if_false, hflip]
    exact Runs.br_if_bool rfl

/-! ## The memory relation under the writes of `initcard` -/

section Relation

variable {m : ByteArray} {g : Globals}

theorem u8_set!_ne {a b : Nat} {v : UInt8} (h : a ≠ b) : u8 (m.set! a v) b = u8 m b := by
  simp [u8, ByteArray.get!_set!_ne _ _ _ _ h]

theorem u8_set!_same {a : Nat} {v : UInt8} (h : a < m.size) : u8 (m.set! a v) a = v.toNat := by
  simp [u8, h]

/-- A write below `lo` or above `hi` does not change a read inside `[lo, hi)`. -/
theorem readLE_set!_outside {a b n : Nat} {v : UInt8} (h : a < b ∨ b + n ≤ a) :
    readLE (m.set! a v) b n = readLE m b n :=
  readLE_congr fun j _ => ByteArray.get!_set!_ne _ _ _ _ (by omega)

theorem GlobalsAt.set_card2pile (hg : GlobalsAt m g) {c : Nat} (hc : c < 64) (v : UInt8) :
    GlobalsAt (m.set! (c + 2098624) v) { g with card2pile := g.card2pile.set c v hc } where
  size := by simpa using hg.size
  pos2card p d hp hd := by
    rw [u8_set!_ne (by simp only [pos2cardAddr]; omega)]; exact hg.pos2card p d hp hd
  card2pile c' h := by
    simp only [Vector.getElem_set]
    by_cases hcc : c = c'
    · subst hcc
      rw [show card2pileAddr + c = c + 2098624 by simp [card2pileAddr]; omega,
        u8_set!_same (by have := hg.size; simp [stackTop] at this; omega)]
      simp
    · rw [u8_set!_ne (by simp only [card2pileAddr]; omega)]; simp [hcc, hg.card2pile c' h]
  card2depth c' h := by
    rw [u8_set!_ne (by simp only [card2depthAddr]; omega)]; exact hg.card2depth c' h
  hashmap i h := by
    simp only [u16]; rw [readLE_set!_outside (by simp [hashmapAddr, BIG_HASH_SIZE] at h ⊢; omega)]
    exact hg.hashmap i h
  hit := by simp only [u32]; rw [readLE_set!_outside (by simp [hitAddr]; omega)]; exact hg.hit
  miss := by simp only [u32]; rw [readLE_set!_outside (by simp [missAddr]; omega)]; exact hg.miss

theorem GlobalsAt.set_card2depth (hg : GlobalsAt m g) {c : Nat} (hc : c < 64) (v : UInt8) :
    GlobalsAt (m.set! (c + 2098688) v) { g with card2depth := g.card2depth.set c v hc } where
  size := by simpa using hg.size
  pos2card p d hp hd := by
    rw [u8_set!_ne (by simp only [pos2cardAddr]; omega)]; exact hg.pos2card p d hp hd
  card2pile c' h := by
    rw [u8_set!_ne (by simp only [card2pileAddr]; omega)]; exact hg.card2pile c' h
  card2depth c' h := by
    simp only [Vector.getElem_set]
    by_cases hcc : c = c'
    · subst hcc
      rw [show card2depthAddr + c = c + 2098688 by simp [card2depthAddr]; omega,
        u8_set!_same (by have := hg.size; simp [stackTop] at this; omega)]
      simp
    · rw [u8_set!_ne (by simp only [card2depthAddr]; omega)]; simp [hcc, hg.card2depth c' h]
  hashmap i h := by
    simp only [u16]; rw [readLE_set!_outside (by simp [hashmapAddr, BIG_HASH_SIZE] at h ⊢; omega)]
    exact hg.hashmap i h
  hit := by simp only [u32]; rw [readLE_set!_outside (by simp [hitAddr]; omega)]; exact hg.hit
  miss := by simp only [u32]; rw [readLE_set!_outside (by simp [missAddr]; omega)]; exact hg.miss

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
        u8_set!_same (by have := hg.size; simp [stackTop] at this; omega)]
      simp
    · rw [u8_set!_ne (by simp only [pos2cardAddr]; omega)]
      by_cases hpp : p = p'
      · subst hpp
        have hdd : d ≠ d' := fun h => hpd ⟨rfl, h⟩
        simp [hdd, hg.pos2card p d' hp hd']
      · simp [hpp, hg.pos2card p' d' hp' hd']
  card2pile c' h := by
    rw [u8_set!_ne (by simp only [card2pileAddr]; omega)]; exact hg.card2pile c' h
  card2depth c' h := by
    rw [u8_set!_ne (by simp only [card2depthAddr]; omega)]; exact hg.card2depth c' h
  hashmap i h := by
    simp only [u16]; rw [readLE_set!_outside (by simp [hashmapAddr, BIG_HASH_SIZE] at h ⊢; omega)]
    exact hg.hashmap i h
  hit := by simp only [u32]; rw [readLE_set!_outside (by simp [hitAddr]; omega)]; exact hg.hit
  miss := by simp only [u32]; rw [readLE_set!_outside (by simp [missAddr]; omega)]; exact hg.miss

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

/-- `memory.fill` of the hash table zeroes the Lean `hashmap` too (`Solver.init`). -/
theorem GlobalsAt.fill_hashmap (hg : GlobalsAt m g) :
    GlobalsAt (fillBytes m 1472 2097152 (UInt8.ofNat 0))
      { g with hashmap := mkVector BIG_HASH_SIZE (UInt16.ofNat 0) } := by
  have hsz := hg.size
  simp only [stackTop] at hsz
  have hfill := fun b => fillBytes_get! (m := m) (a := 1472) (n := 2097152) (x := UInt8.ofNat 0)
    b (by omega)
  have hout : ∀ b, 2098624 ≤ b → (fillBytes m 1472 2097152 (UInt8.ofNat 0)).get! b = m.get! b :=
    fun b hb => by rw [hfill]; simp; omega
  refine ⟨by simpa using hg.size, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p d hp hd
    simp only [u8, readLE_one]; rw [hout _ (by simp [pos2cardAddr] <;> omega)]
    simpa [u8] using hg.pos2card p d hp hd
  · intro c h
    simp only [u8, readLE_one]; rw [hout _ (by simp [card2pileAddr] <;> omega)]
    simpa [u8] using hg.card2pile c h
  · intro c h
    simp only [u8, readLE_one]; rw [hout _ (by simp [card2depthAddr] <;> omega)]
    simpa [u8] using hg.card2depth c h
  · intro i h
    simp only [u16, readLE]
    rw [readLE_go_zero _ _ _ _ (fun k hk => by
      rw [hfill, if_pos (by simp [hashmapAddr, BIG_HASH_SIZE] at h ⊢; omega)]; rfl)]
    simp [mkVector]
  · simp only [u32]
    rw [readLE_congr (fun j _ => hout _ (by simp [hitAddr]; omega))]; exact hg.hit
  · simp only [u32]
    rw [readLE_congr (fun j _ => hout _ (by simp [missAddr]; omega))]; exact hg.miss

end Relation

/-! ## The Lean loop body

`initBody` is the body of `Solver.initcard`'s `for` loop as the `do`
elaborator produces it (as in `InitCard.lean`, which is not imported here
because it needs mathlib). -/

def initBody (cardshuffle : Vector UInt8 52) (i : Nat) (_r : PUnit) :
    EStateM Error Globals (ForInStep PUnit) := do
  let ci ← cardshuffle.getE (UInt32.ofNat i)
  have suit : UInt8 := (ci - 1) / 13
  have card : UInt8 := CARD suit (ci - 13 * suit)
  let g ← get
  let __do_lift ← g.card2pile.setE card.toUInt32 (UInt8.ofNat (i % 10))
  have g : Globals := { g with card2pile := __do_lift }
  let __do_lift ← g.card2depth.setE card.toUInt32 (UInt8.ofNat (i / 10))
  have g : Globals := { g with card2depth := __do_lift }
  have __do_jp : Unit → Globals → EStateM Error Globals (ForInStep PUnit) := fun _ g => do
    set g
    pure (ForInStep.yield PUnit.unit)
  if i < 50 then do
      let innerVec ← g.pos2card.getE (UInt32.ofNat (i % 10))
      let innerVec ← innerVec.setE (UInt32.ofNat (i / 10)) card
      let __do_lift ← g.pos2card.setE (UInt32.ofNat (i % 10)) innerVec
      have g : Globals := { g with pos2card := __do_lift }
      __do_jp () g
    else __do_jp () g

theorem initcard_eq (sh : Vector UInt8 52) :
    initcard sh = (do init; forIn (List.range 52) PUnit.unit (initBody sh); pure ()) := rfl

set_option maxRecDepth 100000 in
theorem card_all : ∀ n, n < 256 → 1 ≤ n → n ≤ 52 →
    (CARD ((UInt8.ofNat n - 1) / 13) (UInt8.ofNat n - 13 * ((UInt8.ofNat n - 1) / 13))).toNat =
      cardOf n := by
  decide

theorem card_toNat {ci : UInt8} (h1 : 1 ≤ ci.toNat) (h2 : ci.toNat ≤ 52) :
    (CARD ((ci - 1) / 13) (ci - 13 * ((ci - 1) / 13))).toNat = cardOf ci.toNat := by
  have := card_all ci.toNat ci.toNat_lt h1 h2
  rwa [UInt8.ofNat_toNat] at this

/-- One iteration, both sides: the Lean body succeeds, and its result is
related to the wasm memory after `memStep`. -/
theorem initBody_sim {m : ByteArray} {g : Globals} (hg : GlobalsAt m g)
    (sh : Vector UInt8 52) (k : Nat) (hk : k < 52)
    (h1 : 1 ≤ (sh[k]'hk).toNat) (h2 : (sh[k]'hk).toNat ≤ 52) :
    ∃ g', initBody sh k PUnit.unit g = .ok (ForInStep.yield PUnit.unit) g' ∧
      GlobalsAt (memStep m k (sh[k]'hk)) g' := by
  have hc := card_toNat h1 h2
  have hc64 : cardOf (sh[k]'hk).toNat < 64 := by unfold cardOf; omega
  have htu : ∀ x : UInt8, x.toUInt32.toNat = x.toNat := fun _ => rfl
  have hidx : (UInt32.ofNat k).toNat = k := by rw [UInt32.toNat_ofNat']; omega
  have hmod : (UInt32.ofNat (k % 10)).toNat = k % 10 := by rw [UInt32.toNat_ofNat']; omega
  have hdiv : (UInt32.ofNat (k / 10)).toNat = k / 10 := by rw [UInt32.toNat_ofNat']; omega
  have hp : k % 10 < 10 := by omega
  have hcard : CARD ((sh[k]'hk - 1) / 13) (sh[k]'hk - 13 * ((sh[k]'hk - 1) / 13)) =
      UInt8.ofNat (cardOf (sh[k]'hk).toNat) := by
    rw [← hc, UInt8.ofNat_toNat]
  have hc' : (CARD ((sh[k]'hk - 1) / 13) (sh[k]'hk - 13 * ((sh[k]'hk - 1) / 13))).toNat < 64 := by
    rw [hc]; exact hc64
  have hcN : (UInt8.ofNat (cardOf (sh[k]'hk).toNat)).toNat = cardOf (sh[k]'hk).toNat := by
    rw [UInt8.toNat_ofNat']; omega
  have hA := GlobalsAt.set_card2pile hg hc64 (UInt8.ofNat (k % 10))
  have hB := GlobalsAt.set_card2depth hA hc64 (UInt8.ofNat (k / 10))
  by_cases h50 : k < 50
  · have hd : k / 10 < 5 := by omega
    have hC := GlobalsAt.set_pos2card hB hp hd (UInt8.ofNat (cardOf (sh[k]'hk).toNat))
    refine ⟨_, ?_, by simpa [memStep, show k ≤ 49 by omega] using hC⟩
    unfold initBody
    simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, set, EStateM.set,
      pure, EStateM.pure, Vector.getE, Vector.setE, getElem?_pos, hidx, hk, htu, hmod, hdiv,
      hp, hd, dif_pos, if_pos h50, hcard, hcN, hc64]
  · refine ⟨_, ?_, by simpa [memStep, show ¬ k ≤ 49 by omega] using hB⟩
    unfold initBody
    simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, set, EStateM.set,
      pure, EStateM.pure, Vector.getE, Vector.setE, getElem?_pos, hidx, hk, htu,
      dif_pos, if_neg h50, hcard, hcN, hc64]

/-! ## The loops in lockstep -/

theorem memStep_size (m : ByteArray) (k : Nat) (ci : UInt8) : (memStep m k ci).size = m.size := by
  unfold memStep; split <;> simp

theorem memStep_get!_high {m : ByteArray} {k : Nat} {ci : UInt8} (hci : ci.toNat ≤ 52) {a : Nat}
    (ha : 2098802 ≤ a) : (memStep m k ci).get! a = m.get! a := by
  have hc : cardOf ci.toNat < 64 := by unfold cardOf; omega
  unfold memStep
  split
  · rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), ByteArray.get!_set!_ne _ _ _ _ (by omega),
      ByteArray.get!_set!_ne _ _ _ _ (by omega)]
  · rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), ByteArray.get!_set!_ne _ _ _ _ (by omega)]

theorem loop_sim {σ} (env : Env σ) (st : Store σ) (e : BitVec 32) (sh : Vector UInt8 52)
    (hsh : ∀ i (h : i < 52), 1 ≤ (sh[i]'h).toNat ∧ (sh[i]'h).toNat ≤ 52)
    (he1 : 2098802 ≤ e.toNat) :
    ∀ n k (m : ByteArray) (g : Globals) (l2 l3 l4 : BitVec 32), k + n = 52 → 0 < n →
      GlobalsAt m g → m.size < 2 ^ 32 → e.toNat + 52 ≤ m.size →
      (∀ j (hj : j < 52), k ≤ j → m.get! (e.toNat + j) = sh[j]'hj) →
      ∃ g' m' ls, forIn (List.range' k n) PUnit.unit (initBody sh) g = .ok PUnit.unit g' ∧
        RunsI env (.loop .empty loopBody)
          ⟨{ st with mem := m }, [.i32 e, .i32 (BitVec.ofNat 32 k), .i32 l2, .i32 l3, .i32 l4], []⟩
          (.normal, ⟨{ st with mem := m' }, ls, []⟩) ∧
        GlobalsAt m' g' := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro k m g l2 l3 l4 hkn _ hg hsz he hbytes
    have hk : k < 52 := by omega
    obtain ⟨g1, hb, hg1⟩ := initBody_sim hg sh k hk (hsh k hk).1 (hsh k hk).2
    have hsize := hg.size
    simp only [stackTop] at hsize
    have hbody := body_runs env { st with mem := m } e l2 l3 l4 k (sh[k]'hk) hsize hsz he hk
      (hbytes k hk (Nat.le_refl _)) (hsh k hk).1 (hsh k hk).2
    rw [List.range'_succ, List.forIn_cons]
    simp only [bind, EStateM.bind]
    rw [hb]
    cases n with
    | zero =>
      simp only [show k + 1 = 52 by omega, if_true] at hbody
      have hx := RunsI.loop_exit (env := env) (bt := .empty) (body := loopBody)
        (c := ⟨{ st with mem := m }, [.i32 e, .i32 (BitVec.ofNat 32 k), .i32 l2, .i32 l3, .i32 l4], []⟩)
        (np := 0) (nr := 0) rfl hbody
      exact ⟨g1, _, _, rfl, hx, hg1⟩
    | succ n =>
      simp only [show k + 1 ≠ 52 by omega, if_false] at hbody
      obtain ⟨g', m', ls, hl, hr, hg'⟩ := ih (k + 1) (memStep m k (sh[k]'hk)) g1 _ _ _
        (by omega) (by omega) hg1 (by rw [memStep_size]; exact hsz)
        (by rw [memStep_size]; exact he)
        (fun j hj hkj => by
          rw [memStep_get!_high (hsh k hk).2 (by omega)]; exact hbytes j hj (by omega))
      exact ⟨g', m', ls, hl, RunsI.loop_again (env := env) (bt := .empty) (body := loopBody)
        (c := ⟨{ st with mem := m }, [.i32 e, .i32 (BitVec.ofNat 32 k), .i32 l2, .i32 l3, .i32 l4], []⟩)
        (np := 0) (nr := 0) rfl hbody hr, hg'⟩

/-! ## The function -/

/-- **The wasm `initcard` refines the Lean `initcard`.**  Assumptions:
* the module's function 9 is `SolverCode.func9` (with two imports before it,
  and type 1 = `[i32, i32] → []`) — the decoder establishes this for
  `static/solver.wasm`;
* the solver's globals in memory hold some Lean `Globals` `g`;
* the 52 deal entries are in `1…52` and stored at `e`, above the solver's
  globals (the allocator places the buffer in the heap).

Then the Lean `initcard` succeeds with some `g'`, calling function 9 returns,
changing only the memory, and the globals in the new memory hold `g'`. -/
theorem initcard_sim {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hf : env.module.funcs[7]? = some SolverCode.func9)
    (ht : env.module.types[1]? = some ⟨[.i32, .i32], []⟩)
    (sh : Vector UInt8 52) (hsh : ∀ i (h : i < 52), 1 ≤ (sh[i]'h).toNat ∧ (sh[i]'h).toNat ≤ 52)
    (st : Store σ) (g : Globals) (hg : GlobalsAt st.mem g) (hsz : st.mem.size < 2 ^ 32)
    (e : BitVec 32) (he1 : 2098802 ≤ e.toNat) (he2 : e.toNat + 52 ≤ st.mem.size)
    (hbytes : ∀ i (h : i < 52), st.mem.get! (e.toNat + i) = sh[i]'h) (len : BitVec 32) :
    ∃ g' mem', (initcard sh).run g = .ok () g' ∧
      Calls env 9 [.i32 e, .i32 len] st ([], { st with mem := mem' }) ∧
      GlobalsAt mem' g' := by
  have hsize := hg.size
  simp only [stackTop] at hsize
  -- the prologue: `local 1 := 0`, then `memory.fill` of the hash table
  have hpro : Runs env prologue
      ⟨st, [.i32 e, .i32 len] ++ SolverCode.func9.locals.map ValType.default, []⟩
      (.normal, ⟨{ st with mem := fillBytes st.mem 1472 2097152 (UInt8.ofNat 0) },
        [.i32 e, .i32 (BitVec.ofNat 32 0), .i32 0, .i32 0, .i32 0], []⟩) := by
    simp only [prologue, SolverCode.func9, List.map, ValType.default, List.cons_append,
      List.nil_append]
    iterate 6 wstep
    exact Runs.nil _
  have hg0 := GlobalsAt.fill_hashmap hg
  have hfill := fun b => fillBytes_get! (m := st.mem) (a := 1472) (n := 2097152)
    (x := UInt8.ofNat 0) b (by omega)
  obtain ⟨g', m', ls, hl, hr, hg'⟩ := loop_sim env st e sh hsh he1 52 0 _ _ 0 0 0 rfl (by omega)
    hg0 (by simpa using hsz) (by simpa using he2)
    (fun j hj _ => by rw [hfill, if_neg (by omega)]; exact hbytes j hj)
  refine ⟨g', m', ?_, ?_, hg'⟩
  · rw [initcard_eq, List.range_eq_range']
    simp only [EStateM.run, bind, EStateM.bind, init, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, hl, pure, EStateM.pure]
  · have := Calls.func (env := env) (fi := 9) (args := [.i32 e, .i32 len]) (st := st)
      (by omega) (by simpa [himp] using hf) ht
      (Runs.append hpro (Runs.cons hr (Runs.nil _)))
    simpa using this

end Wasm.InitcardSim
