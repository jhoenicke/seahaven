import Seahaven.Webassembly.Relations
import Seahaven.Webassembly.Tactics

/-!
# `memory.copy`

`copyBytes` (the semantics of `memory.copy`) copies the source bytes and leaves the rest; a
position copied byte for byte holds the same `PosType`.
-/

namespace Seahaven.Webassembly
open Wasm Solver


theorem copyBytes_data (m : ByteArray) (d s n : Nat) (hs : s + n ≤ m.size) :
    (copyBytes m d s n).data =
      m.data.extract 0 d ++ (m.data.extract s (s + n) ++ m.data.extract (d + n) m.size) := by
  simp only [copyBytes, ByteArray.copySlice, ByteArray.extract, ByteArray.empty, ByteArray.emptyWithCapacity]
  simp [Nat.min_eq_left (show n ≤ m.size - s by omega), Nat.min_eq_left hs]

theorem copyBytes_size (m : ByteArray) (d s n : Nat) (hs : s + n ≤ m.size) (hd : d + n ≤ m.size) :
    (copyBytes m d s n).size = m.size := by
  have hsz : m.size = m.data.size := rfl
  show (copyBytes m d s n).data.size = m.data.size
  rw [copyBytes_data m d s n hs, Array.size_append, Array.size_append, Array.size_extract,
    Array.size_extract, Array.size_extract]
  omega

theorem copyBytes_in (m : ByteArray) (d s n k : Nat) (hs : s + n ≤ m.size) (hd : d + n ≤ m.size)
    (hk : k < n) : (copyBytes m d s n).get! (d + k) = m.get! (s + k) := by
  have hsz : m.size = m.data.size := rfl
  have h1 : (m.data.extract 0 d).size = d := by rw [Array.size_extract]; omega
  rw [ByteArray.get!_eq_getD, ByteArray.get!_eq_getD, copyBytes_data m d s n hs,
    Array.getElem?_append_right (by omega), h1, show d + k - d = k by omega,
    Array.getElem?_append_left (by rw [Array.size_extract]; omega), Array.getElem?_extract,
    if_pos (by omega)]

theorem copyBytes_out (m : ByteArray) (d s n a : Nat) (hs : s + n ≤ m.size) (hd : d + n ≤ m.size)
    (ha : a < d ∨ d + n ≤ a) : (copyBytes m d s n).get! a = m.get! a := by
  have hsz : m.size = m.data.size := rfl
  have h1 : (m.data.extract 0 d).size = d := by rw [Array.size_extract]; omega
  have h2 : (m.data.extract s (s + n)).size = n := by rw [Array.size_extract]; omega
  rw [ByteArray.get!_eq_getD, ByteArray.get!_eq_getD, copyBytes_data m d s n hs]
  rcases ha with ha | ha
  · rw [Array.getElem?_append_left (by omega), Array.getElem?_extract, if_pos (by omega), Nat.zero_add]
  · rw [Array.getElem?_append_right (by omega), h1, Array.getElem?_append_right (by omega), h2]
    by_cases hlt : a < m.size
    · rw [Array.getElem?_extract, if_pos (by omega), show d + n + (a - d - n) = a by omega]
    · rw [Array.getElem?_extract, if_neg (by omega), getElem?_neg m.data a (by omega)]

theorem execSimple_copy {σ} {store : Store σ} {locals : List Val} {d s n : BitVec 32} {st : List Val}
    (h1 : s.toNat + n.toNat ≤ store.mem.size) (h2 : d.toNat + n.toNat ≤ store.mem.size) :
    execSimple .memory_copy ⟨store, locals, .i32 n :: .i32 s :: .i32 d :: st⟩ =
      some (.ok ⟨{ store with mem := copyBytes store.mem d.toNat s.toNat n.toNat }, locals, st⟩) := by
  simp [execSimple, execMemory, popI32, show ¬ (s.toNat + n.toNat > store.mem.size) by omega,
    show ¬ (d.toNat + n.toNat > store.mem.size) by omega]

theorem readLE_go_shift (m m' : ByteArray) (a b : Nat) :
    ∀ n acc, (∀ k, k < n → m.get! (a + k) = m'.get! (b + k)) →
      readLE.go m a n acc = readLE.go m' b n acc := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro acc h
    simp only [readLE.go]
    rw [h n (by omega)]
    exact ih _ (fun k hk => h k (by omega))

theorem readLE_shift {m m' : ByteArray} {a b n : Nat}
    (h : ∀ k, k < n → m.get! (a + k) = m'.get! (b + k)) : readLE m a n = readLE m' b n :=
  readLE_go_shift m m' a b n 0 h

/-- A position copied byte for byte holds the same `PosType`. -/
theorem PosAt.copy {M M' : ByteArray} {P F : Nat} {G : PosType} (h : PosAt M P G)
    (hc : ∀ k, k < 36 → M'.get! (F + k) = M.get! (P + k)) : PosAt M' F G where
  hash := by
    show readLE M' F 4 = _
    rw [readLE_shift (b := P) (fun k hk => hc k (by omega))]; exact h.hash
  pileDepth i hi := by
    show readLE M' (F + 4 + i) 1 = _
    rw [readLE_one, show F + 4 + i = F + (4 + i) by omega, hc _ (by omega), ← readLE_one,
      show P + (4 + i) = P + 4 + i by omega]; exact h.pileDepth i hi
  pileFlute i hi := by
    show readLE M' (F + 14 + i) 1 = _
    rw [readLE_one, show F + 14 + i = F + (14 + i) by omega, hc _ (by omega), ← readLE_one,
      show P + (14 + i) = P + 14 + i by omega]; exact h.pileFlute i hi
  aces i hi := by
    show readLE M' (F + 24 + i) 1 = _
    rw [readLE_one, show F + 24 + i = F + (24 + i) by omega, hc _ (by omega), ← readLE_one,
      show P + (24 + i) = P + 24 + i by omega]; exact h.aces i hi
  kings i hi := by
    show readLE M' (F + 28 + i) 1 = _
    rw [readLE_one, show F + 28 + i = F + (28 + i) by omega, hc _ (by omega), ← readLE_one,
      show P + (28 + i) = P + 28 + i by omega]; exact h.kings i hi
  usedSpace := by
    show readLE M' (F + 32) 1 = _
    rw [readLE_one, hc 32 (by omega), ← readLE_one]; exact h.usedSpace
  freePiles := by
    show readLE M' (F + 33) 1 = _
    rw [readLE_one, hc 33 (by omega), ← readLE_one]; exact h.freePiles
  busyAces := by
    show readLE M' (F + 34) 1 = _
    rw [readLE_one, hc 34 (by omega), ← readLE_one]; exact h.busyAces

end Seahaven.Webassembly
