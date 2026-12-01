import Seahaven.WebassemblyProof.DrainSim
import Seahaven.RecCheckSound

/-!
# `getSlot` and `setSlot` refine the memo table accesses

Against the closed forms `slotRead`/`slotWrite` of `RecCheckSound.lean`.
-/

namespace Seahaven.WebassemblyProof.SlotProof

open Wasm Solver SolverSpec Seahaven.Webassembly Layout Code Asm

/-- The memo table bytes hold `hm`. -/
def HashAt (mem : ByteArray) (hm : Vector UInt16 BIG_HASH_SIZE) : Prop :=
  ∀ i (h : i < BIG_HASH_SIZE), u16 mem (hashmapAddr + 2 * i) = hm[i].toNat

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

theorem tag_bv (w : UInt16) (hi : UInt32) :
    (BitVec.ofNat 32 w.toNat ^^^ hi.toBitVec) &&& 511#32 = ((w.toUInt32 ^^^ hi) &&& 0x1ff).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem shr9_bv (w : UInt16) : BitVec.ofNat 32 w.toNat >>> 9 = BitVec.ofNat 32 (w >>> 9).toUInt8.toNat := by
  have := w.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, toNat_ofNat32, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, show (9 : UInt16).toNat = 9 from rfl, show 2 ^ (9 % 16) = 512 from rfl]
  omega

theorem getSlot_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fGetSlot - env.module.imports.length]? = some Code.getSlot.toFunc := by
  rw [hmod]; rfl

theorem getSlot_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.getSlot.toFunc.typeIdx]? = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

theorem getSlot_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fGetSlot = some ⟨[.i32], [.i32]⟩ := by
  rw [hmod]; rfl

/-- **`getSlot` returns `slotRead`.** -/
theorem getSlot_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (key : UInt32) (hs : st.mem.size = memBytes) (hm : HashAt st.mem g.hashmap) :
    Calls env fGetSlot [.i32 (BitVec.ofNat 32 key.toNat)] st
      ([.i32 (BitVec.ofNat 32 (slotRead g key).toNat)], st) := by
  have hs' : st.mem.size = 2162688 := hs
  have he := slotEntry_lt key
  have hw : readLE st.mem (2 * (slotEntry key).toNat + 1472) 2 = (slotWord g key).toNat := by
    have := hm _ he
    simp only [u16, hashmapAddr] at this
    rw [show 2 * (slotEntry key).toNat + 1472 = 1472 + 2 * (slotEntry key).toNat by omega]; exact this
  have hl : Code.getSlot.toFunc.locals.map ValType.default =
      [.i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0)] := rfl
  have hwl := (slotWord g key).toNat_lt
  have he' : (slotEntry key).toNat < 1048576 := he
  have hbody : ∃ L, Runs env Code.getSlot.toFunc.body
      ⟨st, [.i32 (BitVec.ofNat 32 key.toNat)] ++ Code.getSlot.toFunc.locals.map ValType.default, []⟩
      (.normal, ⟨st, L, [.i32 (BitVec.ofNat 32 (slotRead g key).toNat)]⟩) := by
    refine ⟨[.i32 (BitVec.ofNat 32 key.toNat), .i32 (slotHigh key).toBitVec,
      .i32 (BitVec.ofNat 32 (2 * (slotEntry key).toNat)), .i32 (BitVec.ofNat 32 (slotWord g key).toNat)], ?_⟩
    rw [hl]
    simp only [FnDef.toFunc, Code.getSlot, asm, List.cons_append, List.nil_append]
    iterate 5 hstep
    rw [high_bv]
    iterate 10 hstep
    rw [entry_bv]
    iterate 3 hstep [hw]
    iterate 6 hstep
    rw [tag_bv]
    by_cases hc : ((slotWord g key).toUInt32 ^^^ slotHigh key) &&& 0x1ff = 0
    · -- a hit: the payload
      have hr : slotRead g key = ((slotWord g key) >>> 9).toUInt8 := by
        rw [slotRead, if_neg (by simpa using hc)]
      rw [hc, hr]
      refine Runs.if_head_else (np := 0) (nr := 1) (sig := .normal) (s := [])
        (c1 := ⟨st, [.i32 (BitVec.ofNat 32 key.toNat), .i32 (slotHigh key).toBitVec,
          .i32 (BitVec.ofNat 32 (2 * (slotEntry key).toNat)),
          .i32 (BitVec.ofNat 32 (slotWord g key).toNat)],
          [.i32 (BitVec.ofNat 32 ((slotWord g key) >>> 9).toUInt8.toNat)]⟩) rfl rfl ?_ (Runs.nil _)
      iterate 3 hstep
      have h512 : ((slotWord g key) >>> 9).toUInt8.toNat = (slotWord g key).toNat / 512 := by
        simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
          show (9 : UInt16).toNat = 9 from rfl, show 2 ^ (9 % 16) = 512 from rfl]
        omega
      rw [h512]
      exact Runs.nil _
    · -- a miss: the free-slot marker
      have hr : slotRead g key = UInt8.ofNat FREESLOT := by
        rw [slotRead, if_pos (by simpa using hc)]
      rw [hr]
      have hne : (((slotWord g key).toUInt32 ^^^ slotHigh key) &&& 0x1ff).toBitVec ≠ 0 :=
        fun h => hc (UInt32.toBitVec_inj.1 (by rw [h]; rfl))
      refine Runs.if_head_then (np := 0) (nr := 1) (sig := .normal) (s := [])
        (c1 := ⟨st, [.i32 (BitVec.ofNat 32 key.toNat), .i32 (slotHigh key).toBitVec,
          .i32 (BitVec.ofNat 32 (2 * (slotEntry key).toNat)),
          .i32 (BitVec.ofNat 32 (slotWord g key).toNat)],
          [.i32 (BitVec.ofNat 32 (UInt8.ofNat FREESLOT).toNat)]⟩) rfl rfl hne ?_ (Runs.nil _)
      hstep
      exact Runs.nil _
  obtain ⟨L, hb⟩ := hbody
  exact Calls.func (by rw [hmod]; decide) (getSlot_func hmod) (getSlot_type hmod) hb

theorem readLE_writeLE_two {m : ByteArray} {a v : Nat} (h : a + 2 ≤ m.size) :
    readLE (writeLE m a 2 v) a 2 = v % 2 ^ 16 := by
  simp only [readLE, readLE.go, writeLE, writeLE.go, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
  simp (disch := ((try simp only [ByteArray.size_set!]); omega)) only [ByteArray.get!_set!_same,
    ByteArray.get!_set!_ne]
  simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMul]
  omega

theorem word_bv (hi : BitVec 32) (v : BitVec 16) :
    ((v.setWidth 32 <<< 9) ||| (hi &&& 511#32)).setWidth 16 = (v <<< 9) ||| (hi.setWidth 16 &&& 511#16) := by
  ext i hi16
  simp [BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

theorem word_eq (hi : UInt32) (v : UInt16) :
    ((BitVec.ofNat 32 v.toNat <<< 9) ||| (hi.toBitVec &&& 511#32)).toNat % 2 ^ 16 =
      ((v <<< 9) ||| (hi.toUInt16 &&& 0x1ff)).toNat := by
  rw [← BitVec.toNat_setWidth]
  have : BitVec.ofNat 32 v.toNat = v.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [this, word_bv]
  rfl

theorem setSlot_func {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcs[fSetSlot - env.module.imports.length]? = some Code.setSlot.toFunc := by
  rw [hmod]; rfl

theorem setSlot_type {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.types[Code.setSlot.toFunc.typeIdx]? = some ⟨[.i32, .i32], []⟩ := by
  rw [hmod]; rfl

theorem setSlot_ftype {σ} {env : Env σ} (hmod : env.module = solverModule) :
    env.module.funcType? fSetSlot = some ⟨[.i32, .i32], []⟩ := by
  rw [hmod]; rfl

/-- **`setSlot` performs `slotWrite`**: only the two bytes of the slot change. -/
theorem setSlot_sim {σ} (env : Env σ) (hmod : env.module = solverModule) (st : Store σ)
    (g : Globals) (key : UInt32) (v : UInt16) (hs : st.mem.size = memBytes)
    (hm : HashAt st.mem g.hashmap) :
    ∃ mem', Calls env fSetSlot [.i32 (BitVec.ofNat 32 key.toNat), .i32 (BitVec.ofNat 32 v.toNat)] st
      ([], { st with mem := mem' }) ∧ HashAt mem' (slotWrite g key v).hashmap ∧
      mem'.size = st.mem.size ∧
      ∀ a, a < 1472 + 2 * (slotEntry key).toNat ∨ 1472 + 2 * (slotEntry key).toNat + 2 ≤ a →
        mem'.get! a = st.mem.get! a := by
  have hs' : st.mem.size = 2162688 := hs
  have he := slotEntry_lt key
  have he' : (slotEntry key).toNat < 1048576 := he
  set W := ((BitVec.ofNat 32 v.toNat <<< 9) ||| ((slotHigh key).toBitVec &&& 511#32)).toNat with hW
  refine ⟨writeLE st.mem (2 * (slotEntry key).toNat + 1472) 2 W, ?_, ?_, by simp, fun a ha => ?_⟩
  · have hl : Code.setSlot.toFunc.locals.map ValType.default = [.i32 (BitVec.ofNat 32 0)] := rfl
    have hbody : Runs env Code.setSlot.toFunc.body
        ⟨st, [.i32 (BitVec.ofNat 32 key.toNat), .i32 (BitVec.ofNat 32 v.toNat)] ++
          Code.setSlot.toFunc.locals.map ValType.default, []⟩
        (.normal, ⟨{ st with mem := writeLE st.mem (2 * (slotEntry key).toNat + 1472) 2 W },
          [.i32 (BitVec.ofNat 32 key.toNat), .i32 (BitVec.ofNat 32 v.toNat), .i32 (slotHigh key).toBitVec],
          []⟩) := by
      rw [hl]
      simp only [FnDef.toFunc, Code.setSlot, asm, List.cons_append, List.nil_append]
      iterate 5 hstep
      rw [high_bv]
      iterate 10 hstep
      rw [entry_bv]
      iterate 7 hstep
      hstep
      exact Runs.nil _
    exact Calls.func (by rw [hmod]; decide) (setSlot_func hmod) (setSlot_type hmod) hbody
  · intro i hi
    have hw := word_eq (slotHigh key) v
    by_cases hie : i = (slotEntry key).toNat
    · subst hie
      simp only [u16, hashmapAddr]
      rw [show 1472 + 2 * (slotEntry key).toNat = 2 * (slotEntry key).toNat + 1472 by omega,
        readLE_writeLE_two (by omega), hW, hw]
      simp [slotWrite]
    · simp only [u16, hashmapAddr]
      rw [readLE_writeLE_disjoint (by omega)]
      have := hm i hi
      simp only [u16, hashmapAddr] at this
      rw [this]
      simp [slotWrite, Ne.symm hie]
  · rw [writeLE_get!_outside (by omega)]

end Seahaven.WebassemblyProof.SlotProof
