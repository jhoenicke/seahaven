import Seahaven.Wasm.Func6Prologue

/-!
# Func 6: the inlined `computeComponentKingBits`

`f6mid` tests `1 ≤ freePiles ≤ 3` (as `(freePiles - 1) & 255 ≤ 2`); `f6comp` is the guarded
block.  Its loop runs over the configurations of block `freePiles - 1`, computes each one's
effective space exactly as `computeKingSpaces` does (`cHead`, `cSuit0`, `cSuit`; the fourth
suit folded into `cTail`'s `select`), and sets bit `i` when the space is `< 5`.  The result
indexes `componentTable` (address `1360`) and lands in local 16.

Locals here: 1 = the space, 3 = `i`, 5 = `&grlex2bits[shiftValue']`, 7 = `numBits'`,
8 = the result bits, 10 = the configuration byte; 9 = `&closureInfos[freePiles]`.
-/

namespace Wasm.Func6Comp

open Wasm SolverLayout Solver Func6Code Func6Contract Func6Entry Func6KS Func6Prologue

def cHead : List Instr :=
  [.local_get 4, .local_set 1, .local_get 3, .local_get 5, .binop .i32 .add,
   .load .i32 .w8 false ⟨0, 0⟩, .local_tee 10]

def cSuit0 : List Instr :=
  [.i32_const 1, .binop .i32 .and, .eqz .i32,
   .if_ .empty [.local_get 13, .local_get 19, .load .i32 .w8 false ⟨0, 0⟩, .i32_const 15,
     .binop .i32 .and, .binop .i32 .add, .local_set 1] []]

def cSuit (k off : Nat) : List Instr :=
  [.local_get 10, .i32_const (UInt32.ofNat k), .binop .i32 .and, .eqz .i32,
   .if_ .empty [.local_get 1, .local_get 0, .load .i32 .w8 false ⟨0, off⟩, .i32_const 15,
     .binop .i32 .and, .binop .i32 .add, .i32_const 13, .binop .i32 .sub, .local_set 1] []]

def cTail : List Instr :=
  [.i32_const 1, .local_get 3, .binop .i32 .shl, .i32_const 0, .local_get 10, .i32_const 8,
   .binop .i32 .and,
   .if_ (.val .i32) [.local_get 1]
     [.local_get 1, .local_get 0, .load .i32 .w8 false ⟨0, 31⟩, .i32_const 15, .binop .i32 .and,
      .binop .i32 .add, .i32_const 13, .binop .i32 .sub],
   .i32_const 5, .rel .i32 .lt_s, .select, .local_get 8, .binop .i32 .or, .local_set 8,
   .local_get 3, .i32_const 1, .binop .i32 .add, .local_tee 3, .local_get 7, .rel .i32 .ne,
   .br_if 0]

def cBody : List Instr := cHead ++ cSuit0 ++ cSuit 2 29 ++ cSuit 4 30 ++ cTail

def cPre : List Instr :=
  [.local_get 9, .i32_const 3, .binop .i32 .sub, .load .i32 .w8 false ⟨0, 0⟩, .i32_const 1344,
   .binop .i32 .add, .local_set 5, .i32_const 0, .local_set 3, .i32_const 0, .local_set 8]

def cThen : List Instr :=
  cPre ++ [.loop .empty cBody, .local_get 8, .i32_const 65535, .binop .i32 .and]

def cGuarded : List Instr :=
  [.local_get 9, .i32_const 2, .binop .i32 .sub, .load .i32 .w8 false ⟨0, 0⟩, .local_tee 7,
   .if_ (.val .i32) cThen [.i32_const 0],
   .local_get 9, .i32_const 1, .binop .i32 .sub, .load .i32 .w8 false ⟨0, 0⟩, .binop .i32 .add,
   .load .i32 .w8 false ⟨0, 1360⟩, .local_set 16]

set_option maxRecDepth 10000 in
theorem f6comp_eq : f6comp = .if_ .empty cGuarded [] := rfl

theorem csuit_sim {σ} (env : Env σ) (st : Store σ) (s off P kb : Nat) (x : Int) (ls : List Val)
    (rest : List Instr) (r : Signal × Cfg σ) (hs : s < 8) (hkb : kb < 256)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl10 : ls[10]? = some (.i32 (BitVec.ofNat 32 kb))) (hl1 : ls[1]? = some (.i32 (BitVec.ofInt 32 x)))
    (hP : P + off + 1 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (h : Runs env rest ⟨st, ls.set 1 (.i32 (BitVec.ofInt 32
        (x - refundW kb s ((st.mem.get! (P + off)).toNat % 16)))), []⟩ r) :
    Runs env (cSuit (2 ^ s) off ++ rest) ⟨st, ls, []⟩ r := by
  have h2s : 2 ^ s < 256 := by
    calc 2 ^ s < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) hs
      _ = 256 := rfl
  simp only [cSuit, List.cons_append, List.nil_append]
  wstep [hl10, hlen]
  wstep
  wstep
  wstep
  by_cases hz : kb &&& 2 ^ s = 0
  · simp only [refundW, if_pos hz] at h
    rw [show x - (13 - (((st.mem.get! (P + off)).toNat % 16 : Nat) : Int)) =
      x + ((st.mem.get! (P + off)).toNat % 16 : Nat) - 13 by omega] at h
    apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl) (by simp [hz]) (by decide)
    · wstep [hl1, hlen]
      wstep [hl0, hlen]
      wstep
      wstep
      wstep
      wstep
      wstep
      wstep
      wstep [hlen]
      rw [ofInt_step]
      exact Runs.nil _
    · simp only [afterBlock, List.drop_zero, List.append_nil]
      exact h
  · simp only [refundW, if_neg hz, sub_zero] at h
    have : ls.set 1 (.i32 (BitVec.ofInt 32 x)) = ls := by
      apply List.ext_getElem?
      intro n
      simp only [List.getElem?_set]
      split_ifs with h1 h2 <;> simp_all
    rw [this] at h
    have hne : ¬BitVec.ofNat 32 kb &&& BitVec.ofNat 32 (2 ^ s) = 0#32 := by
      rw [ofNat_and_ofNat (by omega) (by omega)]
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [toNat_ofNat32, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left (by omega))] at this
      exact hz this
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp [hne]) (Runs.nil _)
    simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
    exact h

theorem chead_sim {σ} (env : Env σ) (st : Store σ) (P i sv us kb : Nat) (ls : List Val)
    (rest : List Instr) (r : Signal × Cfg σ) (hus : us < 256) (hi : i < 16) (hsv : sv < 16)
    (hlen : ls.length = 35) (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 us)))
    (hl3 : ls[3]? = some (.i32 (BitVec.ofNat 32 i)))
    (hl5 : ls[5]? = some (.i32 (BitVec.ofNat 32 (1344 + sv))))
    (hl13 : ls[13]? = some (.i32 (BitVec.ofNat 32 us - 13#32)))
    (hl19 : ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))))
    (hkb : (st.mem.get! (i + (1344 + sv))).toNat = kb)
    (hP : P + 36 ≤ st.mem.size) (hbig : 2098812 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (h : Runs env rest ⟨st, ((ls.set 1 (.i32 (BitVec.ofNat 32 us))).set 10 (.i32 (BitVec.ofNat 32 kb))).set 1
        (.i32 (BitVec.ofInt 32 (us - (if kb &&& 1 = 0 then 13 - ((st.mem.get! (P + 28)).toNat % 16 : Nat) else 0 : Int)))), []⟩ r) :
    Runs env (cHead ++ cSuit0 ++ rest) ⟨st, ls, []⟩ r := by
  simp only [cHead, cSuit0, List.cons_append, List.nil_append]
  wstep [hl4, hlen, List.length_set]
  wstep [hlen, List.length_set]
  wstep [hl3, hlen, List.getElem?_set, List.length_set]
  wstep [hl5, hlen, List.getElem?_set, List.length_set]
  wstep
  wstep
  rw [hkb]
  have hkb' : kb < 256 := by rw [← hkb]; exact UInt8.toNat_lt _
  wstep [hlen, List.length_set]
  wstep
  wstep
  wstep
  by_cases hz : kb &&& 1 = 0
  · rw [if_pos hz, show ((us : Int) - (13 - (((st.mem.get! (P + 28)).toNat % 16 : Nat) : Int))) =
        (us + ((st.mem.get! (P + 28)).toNat % 16 : Nat) - 13 : Int) by omega] at h
    apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl) (by simp [hz]) (by decide)
    · wstep [hl13, hlen, List.getElem?_set, List.length_set]
      wstep [hl19, hlen, List.getElem?_set, List.length_set]
      wstep
      wstep
      wstep
      wstep
      wstep [hlen, List.length_set]
      rw [ofNat_step0]
      exact Runs.nil _
    · simp only [afterBlock, List.drop_zero, List.append_nil]
      exact h
  · rw [if_neg hz] at h
    have hne : ¬BitVec.ofNat 32 (kb % 2) = 0#32 := by
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.and_one_is_mod] at hz
      omega
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp; exact hne) (Runs.nil _)
    simp only [afterBlock, List.drop_zero, List.append_nil]
    have hv : BitVec.ofInt 32 ((us : Int) - 0) = BitVec.ofNat 32 us := by simp
    have hl : ((ls.set 1 (Val.i32 (BitVec.ofNat 32 us))).set 10 (Val.i32 (BitVec.ofNat 32 kb))).set 1
        (Val.i32 (BitVec.ofNat 32 us)) = (ls.set 1 (Val.i32 (BitVec.ofNat 32 us))).set 10 (Val.i32 (BitVec.ofNat 32 kb)) := by
      apply List.ext_getElem?
      intro n
      simp only [List.getElem?_set, List.length_set]
      split_ifs <;> first | rfl | omega
    rw [hv, hl] at h
    exact h


theorem slt5_iff (x : Int) (h1 : -100 ≤ x) (h2 : x ≤ 300) :
    (BitVec.ofInt 32 x).slt 5#32 = decide (x < 5) := by
  simp only [BitVec.slt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have : (5#32 : BitVec 32).toInt = 5 := by decide
  rw [this]

theorem ofNat32_ne {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a ≠ b) :
    ¬BitVec.ofNat 32 a = BitVec.ofNat 32 b := fun h0 => h (by
  have := congrArg BitVec.toNat h0
  simp only [toNat_ofNat32] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

theorem ctail_rest {σ} (env : Env σ) (st : Store σ) (i nbc r : Nat) (x3 : Int) (ls : List Val)
    (hlen : ls.length = 35) (hl3 : ls[3]? = some (.i32 (BitVec.ofNat 32 i)))
    (hl7 : ls[7]? = some (.i32 (BitVec.ofNat 32 nbc))) (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 r)))
    (hi : i < 16) (hnbc : nbc < 256) (hr : r < 65536) (hx1 : -100 ≤ x3) (hx2 : x3 ≤ 300) :
    Runs env [.i32_const 5, .rel .i32 .lt_s, .select, .local_get 8, .binop .i32 .or, .local_set 8,
      .local_get 3, .i32_const 1, .binop .i32 .add, .local_tee 3, .local_get 7, .rel .i32 .ne, .br_if 0]
      ⟨st, ls, [.i32 (BitVec.ofInt 32 x3), .i32 0#32, .i32 (BitVec.ofNat 32 (2 ^ i))]⟩
      (if i + 1 = nbc then .normal else .br 0,
        ⟨st, (ls.set 8 (.i32 (BitVec.ofNat 32 ((if x3 < 5 then 2 ^ i else 0) ||| r)))).set 3
          (.i32 (BitVec.ofNat 32 (i + 1))), []⟩) := by
  have h2i : 2 ^ i < 65536 := by
    calc 2 ^ i < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) hi
      _ = 65536 := rfl
  kstep [hlen]
  kstep [hlen, slt5_iff x3 hx1 hx2]
  by_cases h5 : x3 < 5
  · simp only [h5, decide_true, if_true]
    kstep [hlen]
    kstep [hl8, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hl3, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hl7, hlen]
    kstep [hlen]
    by_cases he : i + 1 = nbc
    · rw [if_pos he]
      exact Runs.br_if_not (s := []) (by simp [he]) (Runs.nil _)
    · rw [if_neg he]
      exact Runs.br_if_taken (s := []) (v := 1#32) (by simp [ofNat32_ne (by omega) (by omega) he]) (by decide)
  · simp only [h5, decide_false, if_false]
    kstep [hlen]
    kstep [hl8, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hl3, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hl7, hlen]
    kstep [hlen]
    by_cases he : i + 1 = nbc
    · rw [if_pos he]
      exact Runs.br_if_not (s := []) (by simp [he]) (Runs.nil _)
    · rw [if_neg he]
      exact Runs.br_if_taken (s := []) (v := 1#32) (by simp [ofNat32_ne (by omega) (by omega) he]) (by decide)

theorem ctail_sim {σ} (env : Env σ) (st : Store σ) (P i nbc kb r : Nat) (x : Int) (ls : List Val)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl1 : ls[1]? = some (.i32 (BitVec.ofInt 32 x))) (hl3 : ls[3]? = some (.i32 (BitVec.ofNat 32 i)))
    (hl7 : ls[7]? = some (.i32 (BitVec.ofNat 32 nbc))) (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 r)))
    (hl10 : ls[10]? = some (.i32 (BitVec.ofNat 32 kb)))
    (hi : i < 16) (hnbc : nbc < 256) (hkb : kb < 256) (hr : r < 65536) (hx1 : -60 ≤ x) (hx2 : x ≤ 255)
    (hP : P + 36 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32) :
    Runs env cTail ⟨st, ls, []⟩
      (if i + 1 = nbc then .normal else .br 0,
        ⟨st, (ls.set 8 (.i32 (BitVec.ofNat 32
          ((if x - refundW kb 3 ((st.mem.get! (P + 31)).toNat % 16) < 5 then 2 ^ i else 0) ||| r)))).set 3
          (.i32 (BitVec.ofNat 32 (i + 1))), []⟩) := by
  have h2i : 2 ^ i < 65536 := by
    calc 2 ^ i < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) hi
      _ = 65536 := rfl
  generalize hV : (st.mem.get! (P + 31)).toNat % 16 = V
  have hV16 : V < 16 := by rw [← hV]; omega
  simp only [cTail]
  kstep [hlen]
  kstep [hl3, hlen]
  kstep [hlen]
  kstep [hlen]
  kstep [hl10, hlen]
  kstep [hlen]
  kstep [hlen]
  by_cases hz : kb &&& 8 = 0
  · have hr3 : x - refundW kb 3 V = x + V - 13 := by simp only [refundW, show (2:Nat) ^ 3 = 8 from rfl, if_pos hz]; omega
    rw [hr3]
    apply Runs.if_head_else (np := 0) (nr := 1) (s := [.i32 0#32, .i32 (BitVec.ofNat 32 (2 ^ i))]) (by rfl)
      (by simp [hz])
    · kstep [hl1, hlen]
      kstep [hl0, hlen]
      kstep [hlen]
      kstep [hlen]
      kstep [hlen]
      rw [hV]
      kstep [hlen]
      kstep [hlen]
      kstep [hlen]
      rw [ofInt_step]
      exact Runs.nil _
    · simp only [afterBlock, List.take_zero, List.drop_zero, List.nil_append, List.cons_append]
      exact ctail_rest env st i nbc r _ ls hlen hl3 hl7 hl8 hi hnbc hr (by omega) (by omega)
  · have hr3 : x - refundW kb 3 V = x := by simp only [refundW, show (2:Nat) ^ 3 = 8 from rfl, if_neg hz]; omega
    rw [hr3]
    apply Runs.if_head_then (np := 0) (nr := 1) (s := [.i32 0#32, .i32 (BitVec.ofNat 32 (2 ^ i))])
      (v := BitVec.ofNat 32 (kb &&& 8)) (by rfl) rfl (ofNat32_ne (lt_of_le_of_lt Nat.and_le_left (by omega)) (by decide) hz)
    · kstep [hl1, hlen]
      exact Runs.nil _
    · simp only [afterBlock, List.take_zero, List.drop_zero, List.nil_append, List.cons_append]
      exact ctail_rest env st i nbc r _ ls hlen hl3 hl7 hl8 hi hnbc hr (by omega) (by omega)

theorem citer {σ} (env : Env σ) (st : Store σ) (P i sv us nbc r : Nat) (ls : List Val)
    (hus : us < 256) (hi : i < 16) (hsv : sv < 16) (hnbc : nbc < 256) (hr : r < 65536)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl3 : ls[3]? = some (.i32 (BitVec.ofNat 32 i)))
    (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 us)))
    (hl5 : ls[5]? = some (.i32 (BitVec.ofNat 32 (1344 + sv))))
    (hl7 : ls[7]? = some (.i32 (BitVec.ofNat 32 nbc)))
    (hl8 : ls[8]? = some (.i32 (BitVec.ofNat 32 r)))
    (hl13 : ls[13]? = some (.i32 (BitVec.ofNat 32 us - 13#32)))
    (hl19 : ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))))
    (hP : P + 36 ≤ st.mem.size) (hbig : 2098812 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hV : ∀ s, s < 4 → (st.mem.get! (P + 28 + s)).toNat % 16 ≤ 13) :
    ∃ ls', Runs env cBody ⟨st, ls, []⟩ (if i + 1 = nbc then .normal else .br 0, ⟨st, ls', []⟩) ∧
      ls'.length = 35 ∧
      ls'[8]? = some (.i32 (BitVec.ofNat 32 ((if spaceW us (st.mem.get! (i + (1344 + sv))).toNat
          ((st.mem.get! (P + 28)).toNat % 16) ((st.mem.get! (P + 29)).toNat % 16)
          ((st.mem.get! (P + 30)).toNat % 16) ((st.mem.get! (P + 31)).toNat % 16) < 5 then 2 ^ i else 0) ||| r))) ∧
      ls'[3]? = some (.i32 (BitVec.ofNat 32 (i + 1))) ∧
      (∀ k, k ≠ 1 → k ≠ 3 → k ≠ 8 → k ≠ 10 → ls'[k]? = ls[k]?) := by
  have h0 : (st.mem.get! (P + 28)).toNat % 16 ≤ 13 := hV 0 (by omega)
  have h1 : (st.mem.get! (P + 29)).toNat % 16 ≤ 13 := hV 1 (by omega)
  have h2 : (st.mem.get! (P + 30)).toNat % 16 ≤ 13 := hV 2 (by omega)
  have h3 : (st.mem.get! (P + 31)).toNat % 16 ≤ 13 := hV 3 (by omega)
  generalize hkb : (st.mem.get! (i + (1344 + sv))).toNat = kb
  have hkb' : kb < 256 := by rw [← hkb]; exact UInt8.toNat_lt _
  refine ⟨?locs, ?run, ?_, ?_, ?_, ?_⟩
  case run =>
    rw [show cBody = cHead ++ cSuit0 ++ (cSuit (2 ^ 1) 29 ++ (cSuit (2 ^ 2) 30 ++ cTail)) by
      simp only [cBody, List.append_assoc]; rfl]
    apply chead_sim env st P i sv us kb ls _ _ hus hi hsv hlen hl4 hl3 hl5 hl13 hl19 hkb hP hbig hsz
    apply csuit_sim env st 1 29 P kb _ _ _ _ (by decide) hkb' (by simp [hlen])
      (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self, hl0])
      (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self])
      (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self]; rfl) (by omega) hsz
    apply csuit_sim env st 2 30 P kb _ _ _ _ (by decide) hkb' (by simp [hlen])
      (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self, hl0])
      (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self])
      (by simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne, List.getElem?_set_self]; rfl) (by omega) hsz
    have hx0 : (↑us - if kb &&& 1 = 0 then 13 - (((st.mem.get! (P + 28)).toNat % 16 : Nat) : Int) else 0) =
        (us : Int) - refundW kb 0 ((st.mem.get! (P + 28)).toNat % 16) := by simp [refundW]
    rw [hx0]
    refine ctail_sim env st P i nbc kb r ((us : Int) - refundW kb 0 ((st.mem.get! (P + 28)).toNat % 16)
      - refundW kb 1 ((st.mem.get! (P + 29)).toNat % 16) - refundW kb 2 ((st.mem.get! (P + 30)).toNat % 16))
      _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hi hnbc hkb' hr ?_ ?_ hP hsz
    · simp [hlen]
    all_goals first
      | (simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne,
          List.getElem?_set_self, List.set_set, hl0, hl3, hl7, hl8]; done)
      | (simp only [refundW]; split_ifs <;> omega)
  · simp [hlen]
  · simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne,
      List.getElem?_set_self, spaceW]
    rfl
  · simp (disch := (try simp only [List.length_set, hlen]); decide) only [List.getElem?_set_ne,
      List.getElem?_set_self]
  · intro k h1 h3 h8 h10
    simp [List.getElem?_set, Ne.symm h1, Ne.symm h3, Ne.symm h8, Ne.symm h10]

theorem bits_step (r i : Nat) (c : Prop) [Decidable c] (P : Nat → Prop) (hr : r < 2 ^ i)
    (hbits : ∀ b, (r.testBit b = true ↔ b < i ∧ P b)) (hc : c ↔ P i) :
    ((if c then 2 ^ i else 0) ||| r) < 2 ^ (i + 1) ∧
    ∀ b, (((if c then 2 ^ i else 0) ||| r).testBit b = true ↔ b < i + 1 ∧ P b) := by
  have hpw : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨?_, fun b => ?_⟩
  · split_ifs
    · exact Nat.or_lt_two_pow hpw (by omega)
    · simp only [Nat.zero_or]; omega
  · rw [Nat.testBit_or, Bool.or_eq_true, hbits b]
    split_ifs with h
    · rw [Nat.testBit_two_pow]
      constructor
      · rintro (h' | ⟨h1, h2⟩)
        · have := of_decide_eq_true h'; subst this; exact ⟨by omega, hc.1 h⟩
        · exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hb : b = i
        · subst hb; exact Or.inl (decide_eq_true rfl)
        · exact Or.inr ⟨by omega, h2⟩
    · simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hb : b = i
        · subst hb; exact absurd (hc.2 h2) h
        · exact ⟨by omega, h2⟩

theorem cloop {σ} (env : Env σ) (st : Store σ) (P sv us nbc : Nat) (xs : Nat → Int)
    (hxs : ∀ b, b < nbc → xs b = spaceW us (st.mem.get! (b + (1344 + sv))).toNat
          ((st.mem.get! (P + 28)).toNat % 16) ((st.mem.get! (P + 29)).toNat % 16)
          ((st.mem.get! (P + 30)).toNat % 16) ((st.mem.get! (P + 31)).toNat % 16))
    (hus : us < 256) (hsv : sv < 16) (hnbc : nbc ≤ 8)
    (hP : P + 36 ≤ st.mem.size) (hbig : 2098812 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hV : ∀ s, s < 4 → (st.mem.get! (P + 28 + s)).toNat % 16 ≤ 13) :
    ∀ n i r (ls : List Val), i + 1 + n = nbc →
      ls.length = 35 → ls[0]? = some (.i32 (BitVec.ofNat 32 P)) →
      ls[3]? = some (.i32 (BitVec.ofNat 32 i)) →
      ls[4]? = some (.i32 (BitVec.ofNat 32 us)) →
      ls[5]? = some (.i32 (BitVec.ofNat 32 (1344 + sv))) →
      ls[7]? = some (.i32 (BitVec.ofNat 32 nbc)) →
      ls[8]? = some (.i32 (BitVec.ofNat 32 r)) →
      ls[13]? = some (.i32 (BitVec.ofNat 32 us - 13#32)) →
      ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28))) →
      r < 2 ^ i → (∀ b, (r.testBit b = true ↔ b < i ∧ xs b < 5)) →
      ∃ (ls' : List Val) (r' : Nat),
        Runs env [.loop .empty cBody] ⟨st, ls, []⟩ (.normal, ⟨st, ls', []⟩) ∧
        ls'.length = 35 ∧ ls'[8]? = some (.i32 (BitVec.ofNat 32 r')) ∧ r' < 2 ^ nbc ∧
        (∀ b, (r'.testBit b = true ↔ b < nbc ∧ xs b < 5)) ∧
        (∀ k, k ≠ 1 → k ≠ 3 → k ≠ 8 → k ≠ 10 → ls'[k]? = ls[k]?) := by
  intro n
  induction n with
  | zero =>
    intro i r ls hn hlen hl0 hl3 hl4 hl5 hl7 hl8 hl13 hl19 hr hbits
    have hr16 : r < 65536 := lt_of_lt_of_le hr (Nat.pow_le_pow_right (n := 2) (by decide) (show i ≤ 16 by omega))
    obtain ⟨ls1, R, hl1len, hl18, hl13', hl1k⟩ := citer env st P i sv us nbc r ls hus (by omega) hsv
      (by omega) hr16 hlen hl0 hl3 hl4 hl5 hl7 hl8 hl13 hl19 hP hbig hsz hV
    rw [if_pos (show i + 1 = nbc by omega)] at R
    rw [← hxs i (by omega)] at hl18
    obtain ⟨hr1, hb1⟩ := bits_step r i (xs i < 5) (fun b => xs b < 5) hr hbits Iff.rfl
    refine ⟨ls1, _, loop_exit0 R (Runs.nil _), hl1len, hl18, by rw [← hn]; exact hr1,
      fun b => by rw [← hn]; exact hb1 b, hl1k⟩
  | succ n ih =>
    intro i r ls hn hlen hl0 hl3 hl4 hl5 hl7 hl8 hl13 hl19 hr hbits
    have hr16 : r < 65536 := lt_of_lt_of_le hr (Nat.pow_le_pow_right (n := 2) (by decide) (show i ≤ 16 by omega))
    obtain ⟨ls1, R, hl1len, hl18, hl13', hl1k⟩ := citer env st P i sv us nbc r ls hus (by omega) hsv
      (by omega) hr16 hlen hl0 hl3 hl4 hl5 hl7 hl8 hl13 hl19 hP hbig hsz hV
    rw [if_neg (show ¬ i + 1 = nbc by omega)] at R
    rw [← hxs i (by omega)] at hl18
    obtain ⟨hr1, hb1⟩ := bits_step r i (xs i < 5) (fun b => xs b < 5) hr hbits Iff.rfl
    have g := hl1k
    obtain ⟨ls2, r2, R2, hl2len, hl28, hr2, hb2, hl2k⟩ := ih (i + 1) _ ls1 (by omega) hl1len
      (by rw [g 0 (by decide) (by decide) (by decide) (by decide), hl0]) hl13'
      (by rw [g 4 (by decide) (by decide) (by decide) (by decide), hl4])
      (by rw [g 5 (by decide) (by decide) (by decide) (by decide), hl5])
      (by rw [g 7 (by decide) (by decide) (by decide) (by decide), hl7]) hl18
      (by rw [g 13 (by decide) (by decide) (by decide) (by decide), hl13])
      (by rw [g 19 (by decide) (by decide) (by decide) (by decide), hl19]) hr1 hb1
    exact ⟨ls2, r2, loop_again0 R R2, hl2len, hl28, hr2, hb2,
      fun k h1 h3 h8 h10 => by rw [hl2k k h1 h3 h8 h10, g k h1 h3 h8 h10]⟩

theorem comp_lean {g g' : Globals} {p : PosType} {comp : UInt8} (hm : SolverInvMerged g p)
    (hrun : EStateM.run (computeComponentKingBits p) g = .ok comp g') :
    g' = g ∧ (1 ≤ p.freePiles.toNat ∧ p.freePiles.toNat ≤ 3 →
      ∃ result : UInt16,
        (∀ b : Nat, b < 16 → (result.toNat.testBit b = true ↔
          (b < (prevInfo p).numBits.toNat ∧ (blockSpace (prevInfo p).shiftValue p b).toInt ≤ 4))) ∧
        result.toNat < 2 ^ (prevInfo p).numBits.toNat ∧
        comp = componentAt ((prevInfo p).offset.toNat + result.toNat)) ∧
      (¬ (1 ≤ p.freePiles.toNat ∧ p.freePiles.toNat ≤ 3) → comp = 0) := by
  obtain ⟨comp0, h0⟩ := component_run_exists hm
  rw [h0] at hrun
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hrun
  refine ⟨rfl, fun hfp => component_run_eq g p comp0 hfp.1 hfp.2 h0, fun hfp => ?_⟩
  have hguard : ((1 : UInt8) ≤ p.freePiles && p.freePiles ≤ (3 : UInt8)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le,
      show ((1 : UInt8).toNat = 1) from rfl, show ((3 : UInt8).toNat = 3) from rfl]
    omega
  have h1 : EStateM.run (computeComponentKingBits p) g = .ok 0 g := by
    simp only [EStateM.run, computeComponentKingBits, hguard, Bool.false_eq_true,
      reduceIte, pure, EStateM.pure]
  rw [h1] at h0
  exact (EStateM.Result.ok.inj h0).1.symm

theorem cthen_sim {σ} (env : Env σ) (st : Store σ) (P fp us : Nat) (xs : Nat → Int) (ls : List Val)
    (hfp1 : 1 ≤ fp) (hfp3 : fp ≤ 3)
    (hus : us < 256) (hP : P + 36 ≤ st.mem.size) (hbig : 2098812 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hV : ∀ s, s < 4 → (st.mem.get! (P + 28 + s)).toNat % 16 ≤ 13)
    (hsv : (st.mem.get! (1040 + 3 * (fp - 1))).toNat < 16)
    (hnbc : 1 ≤ (st.mem.get! (1040 + 3 * (fp - 1) + 1)).toNat ∧ (st.mem.get! (1040 + 3 * (fp - 1) + 1)).toNat ≤ 8)
    (hxs : ∀ b, b < (st.mem.get! (1040 + 3 * (fp - 1) + 1)).toNat →
      xs b = spaceW us (st.mem.get! (b + (1344 + (st.mem.get! (1040 + 3 * (fp - 1))).toNat))).toNat
          ((st.mem.get! (P + 28)).toNat % 16) ((st.mem.get! (P + 29)).toNat % 16)
          ((st.mem.get! (P + 30)).toNat % 16) ((st.mem.get! (P + 31)).toNat % 16))
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 us)))
    (hl7 : ls[7]? = some (.i32 (BitVec.ofNat 32 (st.mem.get! (1040 + 3 * (fp - 1) + 1)).toNat)))
    (hl9 : ls[9]? = some (.i32 (BitVec.ofNat 32 (1040 + 3 * fp))))
    (hl13 : ls[13]? = some (.i32 (BitVec.ofNat 32 us - 13#32)))
    (hl19 : ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28)))) :
    ∃ (ls' : List Val) (r : Nat),
      Runs env cThen ⟨st, ls, []⟩ (.normal, ⟨st, ls', [.i32 (BitVec.ofNat 32 r)]⟩) ∧
      r < 2 ^ (st.mem.get! (1040 + 3 * (fp - 1) + 1)).toNat ∧
      (∀ b, (r.testBit b = true ↔ b < (st.mem.get! (1040 + 3 * (fp - 1) + 1)).toNat ∧ xs b < 5)) ∧
      ls'.length = 35 ∧ (∀ k, k ≠ 1 → k ≠ 3 → k ≠ 5 → k ≠ 8 → k ≠ 10 → ls'[k]? = ls[k]?) := by
  generalize hsvd : (st.mem.get! (1040 + 3 * (fp - 1))).toNat = sv at hsv hxs
  generalize hnbd : (st.mem.get! (1040 + 3 * (fp - 1) + 1)).toNat = nbc at hnbc hxs hl7 ⊢
  have hmod : (1040 + 3 * fp) % 4294967296 = 1040 + 3 * fp := by omega
  have hmod3 : (1040 + 3 * fp - 3) % 4294967296 = 1040 + 3 * fp - 3 := by omega
  have hsv' : (st.mem.get! (1040 + 3 * fp - 3)).toNat = sv := by
    rw [← hsvd]; congr 3; omega
  -- cPre
  have R1 : Runs env cPre ⟨st, ls, []⟩ (.normal, ⟨st, ((ls.set 5 (.i32 (BitVec.ofNat 32 (1344 + sv)))).set 3
      (.i32 0#32)).set 8 (.i32 0#32), []⟩) := by
    simp only [cPre]
    kstep [hl9, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen, hsv']
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    rw [Nat.add_comm sv 1344]
    exact Runs.nil _
  have hl5' : (((ls.set 5 (.i32 (BitVec.ofNat 32 (1344 + sv)))).set 3 (.i32 0#32)).set 8 (.i32 0#32))[5]? =
      some (.i32 (BitVec.ofNat 32 (1344 + sv))) := by simp [hlen]
  obtain ⟨ls', r', R2, hl'len, hl'8, hr', hb', hl'k⟩ := cloop env st P sv us nbc xs hxs hus hsv hnbc.2 hP hbig hsz hV
    (nbc - 1) 0 0 _ (by omega) (by simp [hlen])
    (by simp [List.getElem?_set, hl0]) (by simp [hlen])
    (by simp [List.getElem?_set, hl4]) hl5'
    (by simp [List.getElem?_set, hl7]) (by simp [hlen])
    (by simp [List.getElem?_set, hl13]) (by simp [List.getElem?_set, hl19]) (by simp) (by simp)
  have hr16 : r' < 65536 := lt_of_lt_of_le hr' (Nat.pow_le_pow_right (n := 2) (by decide) (show nbc ≤ 16 by omega))
  refine ⟨ls', r', ?_, hr', hb', hl'len, fun k h1 h3 h5 h8 h10 => ?_⟩
  · simp only [cThen]
    refine Runs.append R1 ?_
    refine Runs.append (is₁ := [.loop .empty cBody]) R2 ?_
    kstep [hl'8, hl'len]
    kstep [hl'len]
    kstep [hl'len]
    exact Runs.nil _
  · rw [hl'k k h1 h3 h8 h10]
    simp [List.getElem?_set, Ne.symm h3, Ne.symm h5, Ne.symm h8]

theorem guard_iff (fp : Nat) (hfp : fp < 11) :
    ((BitVec.ofNat 32 fp - 1#32 &&& 255#32).ule 2#32 = true) ↔ (1 ≤ fp ∧ fp ≤ 3) := by
  interval_cases fp <;> decide

theorem comp_sim {σ} (env : Env σ) (st : Store σ) (P : Nat) (g g' : Globals) (p : PosType) (comp : UInt8)
    (ls : List Val) (hm : SolverInvMerged g p)
    (hrun : EStateM.run (computeComponentKingBits p) g = .ok comp g')
    (hpos : PosAt st.mem P p) (htab : TablesAt st.mem) (hfp : p.freePiles.toNat < 11)
    (hP : P + 36 ≤ st.mem.size) (hbig : 2098812 ≤ st.mem.size) (hsz : st.mem.size < 2 ^ 32)
    (hlen : ls.length = 35) (hl0 : ls[0]? = some (.i32 (BitVec.ofNat 32 P)))
    (hl4 : ls[4]? = some (.i32 (BitVec.ofNat 32 p.usedSpace.toNat)))
    (hl9 : ls[9]? = some (.i32 (BitVec.ofNat 32 (1040 + 3 * p.freePiles.toNat))))
    (hl13 : ls[13]? = some (.i32 (BitVec.ofNat 32 p.usedSpace.toNat - 13#32)))
    (hl15 : ls[15]? = some (.i32 (BitVec.ofNat 32 p.freePiles.toNat)))
    (hl16 : ls[16]? = some (.i32 0#32))
    (hl19 : ls[19]? = some (.i32 (BitVec.ofNat 32 (P + 28)))) :
    g' = g ∧ ∃ ls' : List Val,
      Runs env (f6mid ++ [f6comp]) ⟨st, ls, []⟩ (.normal, ⟨st, ls', []⟩) ∧ ls'.length = 35 ∧
      ls'[16]? = some (.i32 (BitVec.ofNat 32 comp.toNat)) ∧
      (∀ k, k ≠ 1 → k ≠ 3 → k ≠ 5 → k ≠ 7 → k ≠ 8 → k ≠ 10 → k ≠ 16 → ls'[k]? = ls[k]?) := by
  obtain ⟨hg, hin, hout⟩ := comp_lean hm hrun
  refine ⟨hg, ?_⟩
  have hb := hm.toSolverInvBase
  generalize hfpv : p.freePiles.toNat = fp at hfp hl9 hl15 hin hout
  by_cases hr : 1 ≤ fp ∧ fp ≤ 3
  · obtain ⟨result, hres, hrb, hcomp⟩ := hin hr
    have hpi : prevInfo p = closureInfos[fp - 1] := by
      simp [prevInfo, Vector.get, ← hfpv, show min (p.freePiles.toNat - 1) 10 = p.freePiles.toNat - 1 by omega]
    rw [hpi] at hres hrb hcomp
    have hci := htab.closureInfos (fp - 1) (by omega)
    simp only [u8, readLE_one, closureInfosAddr] at hci
    have hfits : (closureInfos[fp - 1]).shiftValue.toNat + (closureInfos[fp - 1]).numBits.toNat ≤ 16 := by
      have := closureInfo_shift_add_numBits ⟨fp - 1, by omega⟩; simpa [Vector.get] using this
    have hnbpos : 1 ≤ (closureInfos[fp - 1]).numBits.toNat := by
      have := closureInfo_numBits_pos ⟨fp - 1, by omega⟩; simpa [Vector.get] using this
    have hnb6 : (closureInfos[fp - 1]).numBits.toNat ≤ 6 := by
      have hh : ∀ f : Fin 11, (closureInfos.get f).numBits.toNat ≤ 6 := by decide
      simpa [Vector.get] using hh ⟨fp - 1, by omega⟩
    have hoff : (closureInfos[fp - 1]).offset.toNat + 2 ^ (closureInfos[fp - 1]).numBits.toNat ≤ 100 := by
      have hh : ∀ f : Fin 11,
          (closureInfos.get f).offset.toNat + 2 ^ (closureInfos.get f).numBits.toNat ≤ 100 := by decide
      simpa [Vector.get] using hh ⟨fp - 1, by omega⟩
    -- the space bridge, for the configurations of block `fp - 1`
    have hxs : ∀ b, b < (st.mem.get! (1040 + 3 * (fp - 1) + 1)).toNat →
        (blockSpace (closureInfos[fp - 1]).shiftValue p b).toInt =
        spaceW p.usedSpace.toNat (st.mem.get! (b + (1344 + (st.mem.get! (1040 + 3 * (fp - 1))).toNat))).toNat
          ((st.mem.get! (P + 28)).toNat % 16) ((st.mem.get! (P + 29)).toNat % 16)
          ((st.mem.get! (P + 30)).toNat % 16) ((st.mem.get! (P + 31)).toNat % 16) := fun b hb' => by
      rw [hci.2.1] at hb'
      rw [hci.1, space_eq hb st.mem P hpos htab _ b (by omega)]
    have hV : ∀ s, s < 4 → (st.mem.get! (P + 28 + s)).toNat % 16 ≤ 13 := fun s hs => by
      have := hpos.kings s hs; simp only [u8, readLE_one] at this
      rw [this, ← VALUE_toNat]; exact (hb.aces_kings_valid ⟨s, hs⟩).2.2.2.1
    have haddr1 : st.mem.get! (1040 + 3 * fp - 2) = st.mem.get! (1040 + 3 * (fp - 1) + 1) := by
      congr 1; omega
    have haddr2 : st.mem.get! (1040 + 3 * fp - 1) = st.mem.get! (1040 + 3 * (fp - 1) + 2) := by
      congr 1; omega
    have hmod2 : (1040 + 3 * fp - 2) % 4294967296 = 1040 + 3 * fp - 2 := by omega
    have hmod1 : (1040 + 3 * fp - 1) % 4294967296 = 1040 + 3 * fp - 1 := by omega
    have hmod0 : (1040 + 3 * fp) % 4294967296 = 1040 + 3 * fp := by omega
    have hus := p.usedSpace.toNat_lt
    obtain ⟨ls1, r, R1, hr1, hb1, hl1len, hl1k⟩ := cthen_sim env st P fp p.usedSpace.toNat
      (fun b => (blockSpace (closureInfos[fp - 1]).shiftValue p b).toInt)
      (ls.set 7 (.i32 (BitVec.ofNat 32 (st.mem.get! (1040 + 3 * (fp - 1) + 1)).toNat))) hr.1 hr.2 hus hP hbig hsz hV
      (by rw [hci.1]; omega) (by rw [hci.2.1]; omega) hxs (by simp [hlen])
      (by simp [List.getElem?_set, hl0]) (by simp [List.getElem?_set, hl4]) (by simp [hlen])
      (by simp [List.getElem?_set, hl9]) (by simp [List.getElem?_set, hl13]) (by simp [List.getElem?_set, hl19])
    rw [hci.2.1] at hr1 hb1
    -- the loop's bits are Lean's `result`
    have hrr : r = result.toNat := by
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb16 : b < 16
      · rw [Bool.eq_iff_iff, hb1 b, hres b hb16]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hr1 (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hrb (Nat.pow_le_pow_right (by decide) (by omega)))]
    subst hrr
    have hidx : (closureInfos[fp - 1]).offset.toNat + result.toNat < 100 := by omega
    have hct := htab.componentTable _ hidx
    simp only [u8, readLE_one, componentTableAddr] at hct
    have hcomp' : comp = componentTable[(closureInfos[fp - 1]).offset.toNat + result.toNat] := by
      rw [hcomp, componentAt]; simp [Vector.get, show min ((closureInfos[fp - 1]).offset.toNat + result.toNat) 99 =
        (closureInfos[fp - 1]).offset.toNat + result.toNat by omega]
    have hr64 : result.toNat < 64 := lt_of_lt_of_le hrb (Nat.pow_le_pow_right (by decide) hnb6)
    refine ⟨(ls1.set 16 (.i32 (BitVec.ofNat 32 comp.toNat))), ?_, by simp [hl1len], by simp [hl1len], ?_⟩
    · rw [f6comp_eq]
      simp only [f6mid, List.cons_append, List.nil_append]
      kstep [hl15, hlen]
      kstep [hlen]
      kstep [hlen]
      kstep [hlen]
      kstep [hlen]
      kstep [hlen]
      kstep [hlen]
      apply Runs.if_head_then (np := 0) (nr := 0) (s := []) (v := 1#32) (by rfl)
        (by simp only [Num.relop, BitVec.ule, toNat_ofNat32]; simp; omega) (by decide)
      · simp only [cGuarded]
        kstep [hl9, hlen]
        kstep [hlen]
        kstep [hlen]
        kstep [hlen, haddr1]
        kstep [hlen]
        apply Runs.if_head_then (np := 0) (nr := 1) (s := [])
          (v := BitVec.ofNat 32 (st.mem.get! (1040 + 3 * (fp - 1) + 1)).toNat) (by rfl) rfl
          (ofNat32_ne (lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)) (by decide)
            (by rw [hci.2.1]; exact Nat.pos_iff_ne_zero.mp hnbpos))
        · exact R1
        · simp only [afterBlock, List.take, List.drop_zero, List.append_nil]
          kstep [hl1k 9 (by decide) (by decide) (by decide) (by decide) (by decide),
            List.getElem?_set_ne (show 7 ≠ 9 by decide), hl9, hl1len]
          kstep [hl1len]
          kstep [hl1len]
          kstep [hl1len, haddr2]
          kstep [hl1len]
          rw [hci.2.2]
          have hoff' : (closureInfos[fp - 1]).offset.toNat < 256 := UInt8.toNat_lt _
          have haddr3 : st.mem.get! (result.toNat + (closureInfos[fp - 1]).offset.toNat + 1360) =
              st.mem.get! (1360 + ((closureInfos[fp - 1]).offset.toNat + result.toNat)) := by congr 1; omega
          kstep [hl1len, haddr3]
          rw [UInt8.toNat_inj.1 hct, ← hcomp']
          kstep [hl1len]
          exact Runs.nil _
      · simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
        exact Runs.nil _
    · intro k h1 h3 h5 h7 h8 h10 h16
      rw [List.getElem?_set_ne (Ne.symm h16), hl1k k h1 h3 h5 h8 h10, List.getElem?_set_ne (Ne.symm h7)]
  · -- the guard fails: nothing happens, and `comp = 0`
    rw [hout hr]
    refine ⟨ls, ?_, hlen, hl16, fun _ _ _ _ _ _ _ _ => rfl⟩
    rw [f6comp_eq]
    simp only [f6mid, List.cons_append, List.nil_append]
    kstep [hl15, hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    kstep [hlen]
    have hg0 : (BitVec.ofNat 32 fp - 1#32 &&& 255#32).ule 2#32 = false := by
      cases h : (BitVec.ofNat 32 fp - 1#32 &&& 255#32).ule 2#32
      · rfl
      · exact absurd ((guard_iff fp hfp).1 h) hr
    simp only [hg0, Bool.false_eq_true, if_false]
    apply Runs.if_head_else (np := 0) (nr := 0) (s := []) (by rfl) (by simp) (Runs.nil _)
    simp only [afterBlock, List.take_zero, List.drop_zero, List.append_nil]
    exact Runs.nil _

end Wasm.Func6Comp
