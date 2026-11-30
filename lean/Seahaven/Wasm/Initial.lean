import Seahaven.Wasm.SolverModule
import Seahaven.Wasm.SolverLayout
import Wasm.MemLemmas

/-!
# The memory after instantiating the module

* `instantiate_solver`: instantiating `solverModule` gives the zero-filled memory of 290
  pages with the three data segments copied in (`initMem`), the stack pointer at `stackTop`.
* `initMem_get!`: each byte of that memory is the byte of the data segment containing it,
  or the base byte (zero) outside all segments.
* `globalsAt_init`: the solver's globals there are `Solver.emptyGlobals` (all zero).
* `tablesAt_init`: the constant tables are in place.  The ~450 table bytes are checked by
  the kernel against the segment lookup `segByte?`, never building the 19 MB memory.
-/

namespace Wasm.Initial

open Wasm SolverLayout SolverCode

/-! ## Copying a data segment -/

theorem copySlice_size (src dest : ByteArray) (off len : Nat) (hlen : src.size = len)
    (h : off + len ≤ dest.size) : (src.copySlice 0 dest off len).size = dest.size := by
  simp only [ByteArray.copySlice, ByteArray.size, Array.size_append, Array.size_extract]
  simp only [ByteArray.size] at hlen h
  omega

theorem copySlice_get! (src dest : ByteArray) (off len a : Nat) (hlen : src.size = len)
    (h : off + len ≤ dest.size) :
    (src.copySlice 0 dest off len).get! a =
      if off ≤ a ∧ a < off + len then src.get! (a - off) else dest.get! a := by
  simp only [ByteArray.get!_eq_getD, ByteArray.copySlice]
  simp only [ByteArray.size] at hlen h
  rw [Array.getElem?_append, Array.getElem?_append]
  simp only [Array.size_append, Array.size_extract, Array.getElem?_extract]
  have e1 : min off dest.data.size = off := Nat.min_eq_left (by omega)
  have e2 : min len src.data.size = len := Nat.min_eq_left (by omega)
  have e3 : min len (src.data.size - 0) = len := by omega
  simp only [Nat.zero_add, Nat.sub_zero, Nat.min_self, e1, e2, e3]
  by_cases h1 : a < off
  · simp [h1, show a < off + len by omega, show ¬ (off ≤ a) by omega]
  by_cases h2 : a < off + len
  · simp [h1, h2, show off ≤ a by omega, show a - off < len by omega]
  by_cases h3 : a < dest.data.size
  · have : a - (off + len) < dest.size - (off + len) := by simp only [ByteArray.size]; omega
    simp [h1, h2, this, show off + len + (a - (off + len)) = a by omega]
  · have : ¬ a - (off + len) < dest.size - (off + len) := by simp only [ByteArray.size]; omega
    simp [h1, h2, this, Array.getElem?_eq_none (show dest.data.size ≤ a by omega)]

/-! ## Instantiation -/

/-- Copying data segment `d` into `m`, as `instantiate` does. -/
def segCopy (m : ByteArray) (d : Data) : ByteArray :=
  (ByteArray.mk d.bytes.toArray).copySlice 0 m d.offset d.bytes.length

/-- The zero-filled memory of `n` bytes. -/
def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-- The initial memory: 290 zero pages, the data segments copied in. -/
def initMem : ByteArray := solverModule.datas.foldl segCopy (zeros (290 * pageSize))

theorem instantiate_eq {σ} (m : Module) (host : σ) (l : Limits) (hm : m.mems = [l])
    (hds : ∀ d ∈ m.datas, d.offset + d.bytes.length ≤ l.min * pageSize) (c : UInt32)
    (hg : m.globals = [⟨.i32, true, .i32_const c⟩]) :
    instantiate m host =
      .ok (⟨m.datas.foldl segCopy (zeros (l.min * pageSize)), l.max, #[.i32 c.toBitVec], host⟩ :
        Store σ) := by
  unfold instantiate
  simp only [hm, pure_bind]
  have hz : (⟨Array.replicate (l.min * pageSize) 0⟩ : ByteArray).size = l.min * pageSize := by
    simp [ByteArray.size]
  simp only [zeros]
  generalize (⟨Array.replicate (l.min * pageSize) 0⟩ : ByteArray) = s0 at hz ⊢
  generalize m.datas = ds at hds ⊢
  induction ds generalizing s0 with
  | nil => simp [hg, evalConst]; rfl
  | cons d ds ih =>
    have hd := hds d (by simp)
    have hlen : (ByteArray.mk d.bytes.toArray).size = d.bytes.length := by simp [ByteArray.size]
    simp only [List.forIn_cons, List.foldl_cons, show ¬ (d.offset + d.bytes.length > s0.size) by omega,
      if_false, pure_bind]
    exact ih (segCopy s0 d) (by rw [segCopy, copySlice_size _ _ _ _ hlen (by omega), hz])
      (fun d' hd' => hds d' (by simp [hd']))

theorem instantiate_solver {σ} (host : σ) :
    instantiate solverModule host =
      .ok (⟨initMem, some 290, #[.i32 (BitVec.ofNat 32 2164848)], host⟩ : Store σ) :=
  instantiate_eq solverModule host ⟨290, some 290⟩ rfl (by decide +kernel) 2164848 rfl

/-! ## The bytes of the initial memory -/

/-- One data segment over a byte: its byte if it covers address `a`, else `acc`. -/
def segStep (a : Nat) (acc : UInt8) (d : Data) : UInt8 :=
  if d.offset ≤ a ∧ a < d.offset + d.bytes.length then d.bytes[a - d.offset]?.getD 0 else acc

/-- The byte at `a` after copying the segments onto zeros. -/
def initByte (a : Nat) : UInt8 := solverModule.datas.foldl (segStep a) 0

theorem foldl_segCopy_get! (a : Nat) : ∀ (ds : List Data) (base : ByteArray),
    (∀ d ∈ ds, d.offset + d.bytes.length ≤ base.size) →
    (ds.foldl segCopy base).get! a = ds.foldl (segStep a) (base.get! a) := by
  intro ds
  induction ds with
  | nil => intros; rfl
  | cons d ds ih =>
    intro base h
    have hd := h d (by simp)
    have hlen : (ByteArray.mk d.bytes.toArray).size = d.bytes.length := by simp [ByteArray.size]
    simp only [List.foldl_cons]
    rw [ih _ (fun d' hd' => by
      rw [segCopy, copySlice_size _ _ _ _ hlen hd]; exact h d' (by simp [hd']))]
    congr 1
    rw [segCopy, copySlice_get! _ _ _ _ _ hlen hd, segStep]
    split
    · simp [ByteArray.get!_eq_getD]
    · rfl

theorem zeros_get! (n a : Nat) : (zeros n).get! a = 0 := by
  simp only [zeros, ByteArray.get!_eq_getD, Array.getElem?_replicate]
  split <;> rfl

theorem initMem_get! (a : Nat) : initMem.get! a = initByte a := by
  rw [initMem, foldl_segCopy_get! a _ _ (by
    have : (zeros (290 * pageSize)).size = 19005440 := by simp [zeros, ByteArray.size, pageSize]
    rw [this]; decide +kernel), zeros_get!]; rfl

theorem initMem_size : initMem.size = 290 * pageSize := by
  have key : ∀ (ds : List Data) (base : ByteArray), (∀ d ∈ ds, d.offset + d.bytes.length ≤ base.size) →
      (ds.foldl segCopy base).size = base.size := by
    intro ds
    induction ds with
    | nil => intros; rfl
    | cons d ds ih =>
      intro base h
      have hlen : (ByteArray.mk d.bytes.toArray).size = d.bytes.length := by simp [ByteArray.size]
      have hs : (segCopy base d).size = base.size := copySlice_size _ _ _ _ hlen (h d (by simp))
      simp only [List.foldl_cons]
      rw [ih _ (fun d' hd' => by rw [hs]; exact h d' (by simp [hd'])), hs]
  have hz : (zeros (290 * pageSize)).size = 290 * pageSize := by simp [zeros, ByteArray.size]
  rw [initMem, key _ _ (by rw [hz]; decide +kernel), hz]

theorem segStep_out (a : Nat) : ∀ (ds : List Data) (acc : UInt8),
    (∀ d ∈ ds, d.offset + d.bytes.length ≤ a) → ds.foldl (segStep a) acc = acc := by
  intro ds
  induction ds with
  | nil => intros; rfl
  | cons d ds ih =>
    intro acc h
    simp only [List.foldl_cons]
    rw [segStep, if_neg (by have := h d (by simp); omega)]
    exact ih acc (fun d' hd' => h d' (by simp [hd']))

/-- Past the data segments (from 1463 on) the initial memory is zero. -/
theorem initByte_high {a : Nat} (ha : 1463 ≤ a) : initByte a = 0 :=
  segStep_out a _ 0 (fun d hd => by
    have : ∀ d ∈ solverModule.datas, d.offset + d.bytes.length ≤ 1463 := by decide +kernel
    have := this d hd; omega)

/-! ## Reads as functions of the bytes -/

/-- `readLE` over a byte function. -/
def readF (f : Nat → UInt8) (a len : Nat) : Nat :=
  go len 0
where
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc * 256 + (f (a + k)).toNat)

theorem readLE_eq_readF (m : ByteArray) (a len : Nat) :
    readLE m a len = readF (fun j => m.get! j) a len := by
  have : ∀ n acc, readLE.go m a n acc = readF.go (fun j => m.get! j) a n acc := by
    intro n; induction n with
    | zero => intro; rfl
    | succ n ih => intro acc; simp only [readLE.go, readF.go]; exact ih _
  exact this len 0

theorem readInit (a len : Nat) : readLE initMem a len = readF initByte a len := by
  rw [readLE_eq_readF]; simp only [initMem_get!]

theorem readF_zero {f : Nat → UInt8} {a : Nat} : ∀ len, (∀ k, k < len → f (a + k) = 0) →
    readF f a len = 0 := by
  have : ∀ n acc, (∀ k, k < n → f (a + k) = 0) → readF.go f a n acc = acc * 256 ^ n := by
    intro n; induction n with
    | zero => intros; simp [readF.go]
    | succ n ih =>
      intro acc h
      simp only [readF.go, h n (by omega)]
      rw [ih _ (fun k hk => h k (by omega))]
      simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
  intro len h
  show readF.go f a len 0 = 0
  rw [this len 0 h, Nat.zero_mul]

/-! ## The solver's state in the initial memory -/

theorem mkVector_getElem' {α : Type} (n : Nat) (x : α) (i : Nat) (h : i < n) :
    (Solver.mkVector n x)[i] = x := by
  simp [Solver.mkVector, Vector.getElem_mk, List.getElem_replicate]

theorem globalsAt_init : GlobalsAt initMem Solver.emptyGlobals where
  size := by rw [initMem_size]; decide
  pos2card p d hp hd := by
    simp only [u8, readInit]
    rw [readF_zero 1 (fun k _ => initByte_high (by simp only [pos2cardAddr]; omega))]
    simp [Solver.emptyGlobals, mkVector_getElem']
  card2pile c h := by
    simp only [u8, readInit]
    rw [readF_zero 1 (fun k _ => initByte_high (by simp only [card2pileAddr]; omega))]
    simp [Solver.emptyGlobals, mkVector_getElem']
  card2depth c h := by
    simp only [u8, readInit]
    rw [readF_zero 1 (fun k _ => initByte_high (by simp only [card2depthAddr]; omega))]
    simp [Solver.emptyGlobals, mkVector_getElem']
  hashmap i h := by
    simp only [u16, readInit]
    rw [readF_zero 2 (fun k _ => initByte_high (by simp only [hashmapAddr]; omega))]
    simp [Solver.emptyGlobals, mkVector_getElem']
  hit := by
    simp only [u32, readInit]
    rw [readF_zero 4 (fun k _ => initByte_high (by simp only [hitAddr]; omega))]
    simp [Solver.emptyGlobals]
  miss := by
    simp only [u32, readInit]
    rw [readF_zero 4 (fun k _ => initByte_high (by simp only [missAddr]; omega))]
    simp [Solver.emptyGlobals]

theorem tablesAt_init : TablesAt initMem where
  bits2grlex := by simp only [u8, readInit]; decide +kernel
  grlex2bits := by simp only [u8, readInit]; decide +kernel
  closureInfos := by simp only [u8, readInit]; decide +kernel
  subsetTable := by simp only [u16, readInit]; decide +kernel
  pileHashes := by simp only [u32, readInit]; decide +kernel
  kingOnPileMap := by simp only [u16, readInit]; decide +kernel
  componentTable := by simp only [u8, readInit]; decide +kernel

end Wasm.Initial
