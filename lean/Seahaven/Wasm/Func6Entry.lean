import Seahaven.RecCheckSound
import Seahaven.Wasm.Func6Contract
import Seahaven.Wasm.Func6Code

/-!
# Func 6: entry, memo lookup, memo write, epilogue

* `entry_zero`, `entry_hit`, `entry_miss`: the three ways through `f6entry`, against
  `recCheck_run_hash_zero` / `recCheck_run_cached` / the loop branch.  The slot
  arithmetic is bridged to `slotHigh`/`slotEntry`/`slotRead` (`high_bv`, `entry_bv`,
  `tag_iff`, `cached_val`).
* `slot_sim`: `f6slot` writes `slotWrite`'s word, bit for bit (`word_eq`; proved
  bitwise, not by `bv_decide`, to stay on the standard axioms).
* `call_of_block`: the frame setup and the epilogue around the block.
-/

namespace Wasm.Func6Entry

open Wasm SolverLayout Solver Func6Code Func6Contract

/-- A zero local. -/
def z : Val := .i32 0#32

/-- Func 6's locals after `f6pre`: the position `P` in local 0, the frame `F` in local 2. -/
def L0 (P F : Nat) : List Val :=
  [.i32 (BitVec.ofNat 32 P), z, .i32 (BitVec.ofNat 32 F), z, z, z, z, z, z, z,
   z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z]

theorem entry_zero {σ} (env : Env σ) (st : Store σ) (P F : Nat) (p : PosType)
    (hz : p.hash = 0) (hpos : PosAt st.mem P p) (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) :
    Runs env f6entry ⟨st, L0 P F, []⟩ (.br 0, ⟨st, ((L0 P F).set 1 (.i32 0#32)).set 9 (.i32 1#32), []⟩) := by
  have hh := hpos.hash
  rw [hz] at hh
  simp only [u32, UInt32.toNat_zero] at hh
  simp only [f6entry, L0]
  wstep
  wstep [hh]
  wstep
  wstep
  apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl (by decide)
  · iterate 2 wstep
    exact Runs.br_head _
  · rfl

theorem high_bv (h : UInt32) : BitVec.ofNat 32 h.toNat >>> 20 + 1#32 = (slotHigh h).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [slotHigh, BIG_HASH_SIZE, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]

theorem entry_bv (h : UInt32) :
    (((slotHigh h).toBitVec * 65537#32 ^^^ BitVec.ofNat 32 h.toNat) &&& 1048575#32) <<< 1 =
      BitVec.ofNat 32 (2 * (slotEntry h).toNat) := by
  have he := slotEntry_lt h
  have : ((slotHigh h).toBitVec * 65537#32 ^^^ BitVec.ofNat 32 h.toNat) &&& 1048575#32 =
      (slotEntry h).toBitVec := by
    simp [slotEntry, BIG_HASH_SIZE]
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, toNat_ofNat32, UInt32.toNat_toBitVec]
  simp only [BIG_HASH_SIZE] at he
  rw [Nat.shiftLeft_eq]
  omega

theorem tag_iff (g : Globals) (h : UInt32) :
    slotRead g h ≠ UInt8.ofNat FREESLOT ↔
      ((slotHigh h).toBitVec ^^^ BitVec.ofNat 32 (g.hashmap[(slotEntry h).toNat]'(slotEntry_lt h)).toNat) &&& 511#32 = 0#32 := by
  have key : ((slotHigh h).toBitVec ^^^ BitVec.ofNat 32 (slotWord g h).toNat) &&& 511#32 =
      (((slotWord g h).toUInt32 ^^^ slotHigh h) &&& 0x1ff).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.xor_comm]
  have h512 : ((slotWord g h) >>> 9).toUInt8.toNat = (slotWord g h).toNat / 512 := by
    have := (slotWord g h).toNat_lt
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (9 : UInt16).toNat = 9 from rfl, show 2 ^ (9 % 16) = 512 from rfl]
    omega
  have hlt : ((slotWord g h) >>> 9).toUInt8 ≠ UInt8.ofNat FREESLOT := by
    intro he
    have h1 := congrArg UInt8.toNat he
    have := (slotWord g h).toNat_lt
    rw [h512] at h1
    simp [FREESLOT] at h1
    omega
  show slotRead g h ≠ _ ↔ ((slotHigh h).toBitVec ^^^ BitVec.ofNat 32 (slotWord g h).toNat) &&& 511#32 = 0#32
  rw [key, slotRead]
  by_cases hc : ((slotWord g h).toUInt32 ^^^ slotHigh h) &&& 0x1ff = 0
  · rw [hc, if_neg (by decide)]
    exact ⟨fun _ => rfl, fun _ => hlt⟩
  · rw [if_pos (by simpa using hc)]
    constructor
    · intro h; exact absurd rfl h
    · intro h0; exact absurd (UInt32.eq_of_toBitVec_eq (by rw [h0]; rfl)) hc

theorem cached_val (g : Globals) (h : UInt32) (hhit : slotRead g h ≠ UInt8.ofNat FREESLOT) :
    (BitVec.ofNat 32 (g.hashmap[(slotEntry h).toNat]'(slotEntry_lt h)).toNat &&& 65024#32) >>> 9 =
      BitVec.ofNat 32 (slotRead g h).toUInt16.toNat := by
  have ht := (tag_iff g h).1 hhit
  have hr : slotRead g h = ((slotWord g h) >>> 9).toUInt8 := by
    rw [slotRead, if_neg]
    intro hc
    apply hhit
    rw [slotRead, if_pos hc]
  rw [hr, BitVec.ushiftRight_and_distrib]
  apply BitVec.eq_of_toNat_eq
  have := (slotWord g h).toNat_lt
  show ((BitVec.ofNat 32 (slotWord g h).toNat >>> 9) &&& (65024#32 >>> 9)).toNat = _
  have h127 : (65024#32 >>> 9 : BitVec 32) = 127#32 := by decide
  rw [h127]
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, toNat_ofNat32, UInt8.toNat_toUInt16,
    UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    show (9 : UInt16).toNat = 9 from rfl, show 2 ^ (9 % 16) = 512 from rfl,
    show (127#32 : BitVec 32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem entry_hit {σ} (env : Env σ) (st : Store σ) (P F : Nat) (p : PosType) (g : Globals)
    (hz : p.hash ≠ 0) (hpos : PosAt st.mem P p) (hhm : HashAt st.mem g.hashmap)
    (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) (hbig : 2098812 ≤ st.mem.size)
    (hhit : slotRead g p.hash ≠ UInt8.ofNat FREESLOT) :
    ∃ (M' : ByteArray) (ls' : List Val), Runs env f6entry ⟨st, L0 P F, []⟩ (.br 0, ⟨{ st with mem := M' }, ls', []⟩) ∧
      M'.size = st.mem.size ∧ (∀ a, (a < hitAddr ∨ hitAddr + 4 ≤ a) → M'.get! a = st.mem.get! a) ∧
      ls'.length = 35 ∧ ls'[2]? = some (.i32 (BitVec.ofNat 32 F)) ∧
      ls'[9]? = some (.i32 (BitVec.ofNat 32 (slotRead g p.hash).toUInt16.toNat)) := by
  have hh := hpos.hash
  simp only [u32] at hh
  have hw := hhm _ (slotEntry_lt p.hash)
  simp only [u16, hashmapAddr] at hw
  rw [Nat.add_comm] at hw
  have he := slotEntry_lt p.hash
  simp only [BIG_HASH_SIZE] at he
  have ht := (tag_iff g p.hash).1 hhit
  refine ⟨?mem, ?locs, ?run, ?_, ?_, ?_, ?_, ?_⟩
  case run =>
    simp only [f6entry, L0]
    wstep
    wstep [hh]
    wstep
    wstep
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp [show p.hash.toBitVec ≠ 0#32 from fun h0 => hz (UInt32.eq_of_toBitVec_eq h0)]) (Runs.nil _)
    simp only [afterBlock]
    iterate 5 wstep
    simp only [high_bv]
    iterate 10 wstep
    rw [entry_bv]
    wstep [hw]
    iterate 4 wstep
    rw [ht]
    wstep
    apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (by rfl) rfl (by decide)
    · iterate 12 wstep
      exact Runs.br_head _
    · rfl
  · simp [writeLE_size]
  · intro a ha
    simp only [hitAddr] at ha
    exact writeLE_get!_outside (by omega)
  · rfl
  · rfl
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [cached_val g p.hash hhit]

theorem entry_miss {σ} (env : Env σ) (st : Store σ) (P F : Nat) (p : PosType) (g : Globals)
    (hz : p.hash ≠ 0) (hpos : PosAt st.mem P p) (hhm : HashAt st.mem g.hashmap)
    (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) (hbig : 2098812 ≤ st.mem.size)
    (hmiss : slotRead g p.hash = UInt8.ofNat FREESLOT) :
    Runs env f6entry ⟨st, L0 P F, []⟩ (.normal, ⟨st, ((L0 P F).set 1 (.i32 p.hash.toBitVec)).set 4
      (.i32 (BitVec.ofNat 32 (g.hashmap[(slotEntry p.hash).toNat]'(slotEntry_lt p.hash)).toNat)), []⟩) := by
  have hh := hpos.hash
  simp only [u32] at hh
  have hw := hhm _ (slotEntry_lt p.hash)
  simp only [u16, hashmapAddr] at hw
  rw [Nat.add_comm] at hw
  have he := slotEntry_lt p.hash
  simp only [BIG_HASH_SIZE] at he
  have ht : ¬ ((slotHigh p.hash).toBitVec ^^^ BitVec.ofNat 32 (g.hashmap[(slotEntry p.hash).toNat]'(slotEntry_lt p.hash)).toNat) &&& 511#32 = 0#32 :=
    fun h0 => (tag_iff g p.hash).2 h0 hmiss
  simp only [f6entry, L0]
  wstep
  wstep [hh]
  wstep
  wstep
  apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp [show p.hash.toBitVec ≠ 0#32 from fun h0 => hz (UInt32.eq_of_toBitVec_eq h0)]) (Runs.nil _)
  simp only [afterBlock]
  iterate 5 wstep
  simp only [high_bv]
  iterate 10 wstep
  rw [entry_bv]
  wstep [hw]
  iterate 4 wstep
  wstep
  apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp [ht]) (Runs.nil _)
  simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil,
    show BitVec.ofNat 32 p.hash.toNat = p.hash.toBitVec by simp]
  exact Runs.nil _

theorem readLE_writeLE_two {m : ByteArray} {a v : Nat} (h : a + 2 ≤ m.size) :
    readLE (writeLE m a 2 v) a 2 = v % 2 ^ 16 := by
  simp only [readLE, readLE.go, writeLE, writeLE.go, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
  simp (disch := ((try simp only [ByteArray.size_set!]); omega)) only [ByteArray.get!_set!_same,
    ByteArray.get!_set!_ne]
  simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMul]
  omega

theorem word_bv (hi : BitVec 32) (v : BitVec 16) :
    ((hi &&& 511#32) ||| (v.setWidth 32 <<< 9)).setWidth 16 = (v <<< 9) ||| (hi.setWidth 16 &&& 511#16) := by
  ext i hi16
  simp [BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]
  by_cases h9 : i < 9
  · simp [h9]
  · simp only [h9]; simp; exact Bool.or_comm _ _

theorem word_eq (hi : UInt32) (v : UInt16) :
    ((hi.toBitVec &&& 511#32) ||| (BitVec.ofNat 32 v.toNat <<< 9)).toNat % 2 ^ 16 =
      ((v <<< 9) ||| (hi.toUInt16 &&& 0x1ff)).toNat := by
  rw [← BitVec.toNat_setWidth]
  have : BitVec.ofNat 32 v.toNat = v.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [this, word_bv]
  rfl

theorem slot_sim {σ} (env : Env σ) (st : Store σ) (P : Nat) (p : PosType) (gl : Globals) (v : UInt16)
    (ls : List Val) (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl9 : ls[9]? = some (.i32 (BitVec.ofNat 32 v.toNat)))
    (hpos : PosAt st.mem P p) (hhm : HashAt st.mem gl.hashmap)
    (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) (hbig : 2098812 ≤ st.mem.size) :
    ∃ M', Runs env f6slot ⟨st, ls, []⟩ (.normal, ⟨{ st with mem := M' }, (ls.set 4 (.i32 p.hash.toBitVec)).set 0
        (.i32 (slotHigh p.hash).toBitVec), []⟩) ∧
      M'.size = st.mem.size ∧ HashAt M' (slotWrite gl p.hash v).hashmap ∧
      ∀ a, (a < hashmapAddr ∨ hashmapAddr + 2 * BIG_HASH_SIZE ≤ a) → M'.get! a = st.mem.get! a := by
  have hh := hpos.hash
  simp only [u32] at hh
  have he := slotEntry_lt p.hash
  simp only [BIG_HASH_SIZE] at he
  refine ⟨?mem, ?run, ?_, ?_, ?_⟩
  case run =>
    simp only [f6slot]
    wstep [hl0, hlen]
    wstep [hh]
    iterate 5 wstep [hlen]
    simp only [high_bv]
    iterate 9 wstep [hlen, List.getElem?_set, List.length_set]
    rw [entry_bv]
    iterate 8 wstep [hlen, List.getElem?_set, List.length_set, hl9]
    simp only [show BitVec.ofNat 32 p.hash.toNat = p.hash.toBitVec by simp]
    exact Runs.nil _
  · simp
  · intro i hi
    simp only [u16, hashmapAddr, slotWrite]
    by_cases hie : i = (slotEntry p.hash).toNat
    · subst hie
      rw [Nat.add_comm, readLE_writeLE_two (by simp only [BIG_HASH_SIZE] at hi; omega), Vector.getElem_set_self]
      exact word_eq _ v
    · rw [readLE_writeLE_disjoint (by simp only [BIG_HASH_SIZE] at hi; omega), Vector.getElem_set_ne _ _ (Ne.symm hie)]
      exact hhm i hi
  · intro a ha
    simp only [hashmapAddr, BIG_HASH_SIZE] at ha
    exact writeLE_get!_outside (by omega)

theorem call_of_block {σ} (env : Env σ) (himp : env.module.imports.length = 2)
    (hfun6 : env.module.funcs[4]? = some SolverCode.func6)
    (hty0 : env.module.types[0]? = some ⟨[.i32], [.i32]⟩)
    (st : Store σ) (P SP : Nat) (hSPg : st.globals = #[.i32 (BitVec.ofNat 32 SP)]) (hSP : 48 ≤ SP)
    (hSP32 : SP < 2 ^ 32) (M' : ByteArray) (ls' : List Val) (sig : Signal) (v : Nat) (hv : v < 65536)
    (hsig : sig = .normal ∨ sig = .br 0)
    (R : Runs env f6block ⟨{ st with globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] }, L0 P (SP - 48), []⟩
      (sig, ⟨{ st with mem := M', globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] }, ls', []⟩))
    (hl2 : ls'[2]? = some (.i32 (BitVec.ofNat 32 (SP - 48))))
    (hl9 : ls'[9]? = some (.i32 (BitVec.ofNat 32 v))) :
    Calls env 6 [.i32 (BitVec.ofNat 32 P)] st ([.i32 (BitVec.ofNat 32 v)], { st with mem := M' }) := by
  have hloc : SolverCode.func6.locals.map ValType.default = List.replicate 34 (Val.i32 0) := rfl
  have hC := Calls.func (env := env) (fi := 6) (args := [.i32 (BitVec.ofNat 32 P)]) (st := st)
    (ft := ⟨[.i32], [.i32]⟩) (by omega) (by rw [himp]; exact hfun6) hty0
    (sig := .normal) (c := ⟨{ st with mem := M' }, ls', [.i32 (BitVec.ofNat 32 v)]⟩) (by
      rw [Func6Code.func6_body, hloc]
      have hst : st = { st with globals := #[.i32 (BitVec.ofNat 32 SP)] } := by
        cases st; simp only at hSPg; subst hSPg; rfl
      simp only [f6pre, List.cons_append, List.nil_append]
      rw [hst]
      wstep
      wstep
      wstep
      wstep
      wstep
      apply Runs.block_head (np := 0) (nr := 0) (by rfl) (sig := sig)
        (c1 := ⟨{ st with mem := M', globals := #[.i32 (BitVec.ofNat 32 (SP - 48))] }, ls', []⟩)
      · exact R
      · rcases hsig with rfl | rfl <;> simp only [afterBlock] <;> (
          simp only [f6epi, List.take_zero, List.nil_append, List.drop_zero]
          wstep [hl2]
          wstep
          wstep
          rw [show SP - 48 + 48 = SP by omega]
          wstep
          wstep [hl9]
          wstep
          wstep
          exact Runs.nil _)
      )
  simpa using hC

end Wasm.Func6Entry
