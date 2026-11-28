import Wasm.Exec

/-!
# Lemmas about the linear memory

Not part of the trusted specification: read-over-write lemmas for the
`ByteArray` operations the semantics uses (`get!`, `set!`, `readLE`,
`writeLE`, `fillBytes`).
-/

namespace Wasm

theorem ByteArray.get!_eq_getD (m : ByteArray) (a : Nat) : m.get! a = m.data[a]?.getD 0 := by
  rcases m with ⟨d⟩
  simp only [ByteArray.get!, getElem!_def]
  split <;> simp_all <;> rfl

@[simp] theorem ByteArray.get!_set!_same (m : ByteArray) (a : Nat) (v : UInt8) (h : a < m.size) :
    (m.set! a v).get! a = v := by
  rcases m with ⟨d⟩
  simp only [ByteArray.get!_eq_getD, ByteArray.set!, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds]
  simp_all [ByteArray.size]

theorem ByteArray.get!_set!_ne (m : ByteArray) (a b : Nat) (v : UInt8) (h : a ≠ b) :
    (m.set! a v).get! b = m.get! b := by
  rcases m with ⟨d⟩
  simp only [ByteArray.get!_eq_getD, ByteArray.set!, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds, h, if_false]

theorem ByteArray.get!_set! (m : ByteArray) (a b : Nat) (v : UInt8) (h : a < m.size) :
    (m.set! a v).get! b = if a = b then v else m.get! b := by
  split
  · subst_vars; exact ByteArray.get!_set!_same m _ v h
  · exact ByteArray.get!_set!_ne m a b v ‹_›

/-! ## Multi-byte reads and writes -/

theorem readLE_go_congr (m m' : ByteArray) (a : Nat) :
    ∀ n acc, (∀ k, k < n → m.get! (a + k) = m'.get! (a + k)) →
      readLE.go m a n acc = readLE.go m' a n acc := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro acc h
    simp only [readLE.go]
    rw [h n (by omega)]
    exact ih _ (fun k hk => h k (by omega))

/-- A read only depends on the bytes it reads. -/
theorem readLE_congr {m m' : ByteArray} {a n : Nat}
    (h : ∀ k, k < n → m.get! (a + k) = m'.get! (a + k)) : readLE m a n = readLE m' a n :=
  readLE_go_congr m m' a n 0 h

@[simp] theorem readLE_one (m : ByteArray) (a : Nat) : readLE m a 1 = (m.get! a).toNat := by
  simp [readLE, readLE.go]

@[simp] theorem writeLE_one (m : ByteArray) (a v : Nat) :
    writeLE m a 1 v = m.set! a (UInt8.ofNat v) := by
  simp [writeLE, writeLE.go]

theorem writeLE_go_size (a v : Nat) : ∀ n (m : ByteArray), (writeLE.go a v n m).size = m.size := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intro m; simp [writeLE.go, ih]

@[simp] theorem writeLE_size (m : ByteArray) (a n v : Nat) : (writeLE m a n v).size = m.size :=
  writeLE_go_size a v n m

theorem writeLE_go_get!_outside (a v b : Nat) :
    ∀ n (m : ByteArray), (b < a ∨ a + n ≤ b) → (writeLE.go a v n m).get! b = m.get! b := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro m h
    simp only [writeLE.go]
    rw [ih _ (by omega), ByteArray.get!_set!_ne _ _ _ _ (by omega)]

/-- A write leaves the bytes outside its range unchanged. -/
theorem writeLE_get!_outside {m : ByteArray} {a n v b : Nat} (h : b < a ∨ a + n ≤ b) :
    (writeLE m a n v).get! b = m.get! b :=
  writeLE_go_get!_outside a v b n m h

theorem readLE_writeLE_disjoint {m : ByteArray} {a n v b k : Nat}
    (h : b + k ≤ a ∨ a + n ≤ b) : readLE (writeLE m a n v) b k = readLE m b k :=
  readLE_congr fun j hj => writeLE_get!_outside (by omega)

theorem fillBytes_go_size (a : Nat) (x : UInt8) :
    ∀ n (m : ByteArray), (fillBytes.go a x n m).size = m.size := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intro m; simp [fillBytes.go, ih]

@[simp] theorem fillBytes_size (m : ByteArray) (a n : Nat) (x : UInt8) :
    (fillBytes m a n x).size = m.size :=
  fillBytes_go_size a x n m

theorem fillBytes_go_get! (a : Nat) (x : UInt8) (b : Nat) :
    ∀ n (m : ByteArray), a + n ≤ m.size →
      (fillBytes.go a x n m).get! b = if a ≤ b ∧ b < a + n then x else m.get! b := by
  intro n
  induction n with
  | zero => intro m _; simp only [fillBytes.go]; split <;> first | rfl | omega
  | succ n ih =>
    intro m hm
    simp only [fillBytes.go]
    rw [ih _ (by simp; omega), ByteArray.get!_set! _ _ _ _ (by omega)]
    by_cases h1 : a ≤ b ∧ b < a + n
    · simp [h1]; omega
    · by_cases h2 : a + n = b
      · subst h2; simp
      · simp only [h1, if_false, h2]
        split <;> first | rfl | omega

/-- What `memory.fill` leaves in memory. -/
theorem fillBytes_get! {m : ByteArray} {a n : Nat} {x : UInt8} (b : Nat) (hm : a + n ≤ m.size) :
    (fillBytes m a n x).get! b = if a ≤ b ∧ b < a + n then x else m.get! b :=
  fillBytes_go_get! a x b n m hm

/-- A byte write outside a read's range does not change the read. -/
theorem readLE_set!_out {m : ByteArray} {a b n : Nat} {v : UInt8} (h : a < b ∨ b + n ≤ a) :
    readLE (m.set! a v) b n = readLE m b n :=
  readLE_congr fun j _ => ByteArray.get!_set!_ne _ _ _ _ (by omega)

theorem writeLE_go_get!_inside (a v : Nat) :
    ∀ n (m : ByteArray) k, k < n → a + n ≤ m.size →
      (writeLE.go a v n m).get! (a + k) = UInt8.ofNat (v >>> (8 * k)) := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro m k hk hm
    simp only [writeLE.go]
    by_cases hkn : k = n
    · subst hkn
      rw [writeLE_go_get!_outside _ _ _ _ _ (by omega), ByteArray.get!_set!_same _ _ _ (by omega)]
    · rw [ih _ k (by omega) (by simp; omega)]

/-- The bytes a multi-byte write puts into memory. -/
theorem writeLE_get!_inside {m : ByteArray} {a n v k : Nat} (hk : k < n) (hm : a + n ≤ m.size) :
    (writeLE m a n v).get! (a + k) = UInt8.ofNat (v >>> (8 * k)) :=
  writeLE_go_get!_inside a v n m k hk hm

theorem readLE_go_acc (m : ByteArray) (a : Nat) :
    ∀ n acc, readLE.go m a n acc = acc * 256 ^ n + readLE.go m a n 0 := by
  intro n
  induction n with
  | zero => intro acc; simp [readLE.go]
  | succ n ih =>
    intro acc
    simp only [readLE.go]
    rw [ih, ih (0 * 256 + _), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm 256]

theorem readLE_succ (m : ByteArray) (a n : Nat) :
    readLE m a (n + 1) = readLE m a n + (m.get! (a + n)).toNat * 256 ^ n := by
  simp only [readLE, readLE.go]
  rw [readLE_go_acc]; simp only [Nat.zero_mul, Nat.zero_add]; omega

theorem readLE_go_lt (m : ByteArray) (a : Nat) :
    ∀ n acc, readLE.go m a n acc < (acc + 1) * 256 ^ n := by
  intro n
  induction n with
  | zero => intro acc; simp [readLE.go]
  | succ n ih =>
    intro acc
    simp only [readLE.go]
    have h1 := ih (acc * 256 + (m.get! (a + n)).toNat)
    have h2 := (m.get! (a + n)).toNat_lt
    calc _ < (acc * 256 + (m.get! (a + n)).toNat + 1) * 256 ^ n := h1
      _ ≤ (acc + 1) * 256 * 256 ^ n := by
        apply Nat.mul_le_mul_right; simp at h2; omega
      _ = (acc + 1) * 256 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 256]

/-- A read of `n` bytes is below `256 ^ n`. -/
theorem readLE_lt (m : ByteArray) (a n : Nat) : readLE m a n < 256 ^ n := by
  have := readLE_go_lt m a n 0
  simp only [Nat.zero_add, Nat.one_mul] at this
  exact this

/-- Byte `k` of a multi-byte read. -/
theorem readLE_byte (m : ByteArray) (a : Nat) :
    ∀ n k, k < n → (readLE m a n / 256 ^ k) % 256 = (m.get! (a + k)).toNat := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro k hk
    have hX := readLE_lt m a n
    have hb := (m.get! (a + n)).toNat_lt
    rw [readLE_succ]
    by_cases hkn : k = n
    · subst hkn
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt hX, Nat.zero_add, Nat.mod_eq_of_lt (by simpa using hb)]
    · have hk' : k < n := by omega
      obtain ⟨j, rfl⟩ : ∃ j, n = k + (j + 1) := ⟨n - k - 1, by omega⟩
      rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide) : 0 < 256 ^ k),
        Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      exact ih k hk'

theorem readLE_writeLE_four {m : ByteArray} {a v : Nat} (h : a + 4 ≤ m.size) :
    readLE (writeLE m a 4 v) a 4 = v % 2 ^ 32 := by
  simp only [readLE, readLE.go, writeLE, writeLE.go, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
  simp (disch := ((try simp only [ByteArray.size_set!]); omega)) only [ByteArray.get!_set!_same,
    ByteArray.get!_set!_ne]
  simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMul]
  omega

end Wasm
