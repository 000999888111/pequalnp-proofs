import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115957

open PEqualNP.UniformTemplate

def myRules : List Rule := [
  .prev 11,      -- 1: prev SEEN(x1)
  .not 1,        -- 2: ¬prev SEEN(x1)
  .eq 1 2,       -- 3: x1 = x2
  .and 2 3,      -- 4: ¬prev SEEN(x1) ∧ x1 = x2
  .ex 1 4,       -- 5: ¬prev SEEN(x2)
  .lt 2 1,       -- 6: x2 < x1
  .and 5 6,      -- 7: ¬prev SEEN(x2) ∧ x2 < x1
  .ex 2 7,       -- 8: ∃ x2 < x1, ¬prev SEEN(x2)
  .not 8,        -- 9: no smaller unseen
  .and 2 9,      -- 10: CUR(x1)
  .or 1 10,      -- 11: SEEN(x1)
  .E 1 2,        -- 12: E(x1, x2)
  .or 3 12,      -- 13: x1 = x2 ∨ E(x1, x2)
  .not 13,       -- 14: non-edge(x1, x2)
  .and 10 3,     -- 15: CUR(x1) ∧ x1 = x2
  .ex 1 15,      -- 16: CUR(x2)
  .or 10 16,     -- 17: CUR(x1) ∨ CUR(x2)
  .not 17,       -- 18: ¬CUR(x1) ∧ ¬CUR(x2)
  .and 14 18,    -- 19: non-edge outside CUR
  .ex 1 19,      -- 20: ∃ x1, non-edge outside CUR
  .ex 2 20,      -- 21: ∃ x1 x2, non-edge outside CUR
  .not 21,       -- 22: V \ CUR is a clique
  .prev 24,      -- 23: prev hdel
  .or 23 22,     -- 24: hdel
  .ex 1 10,      -- 25: ne_cur (CUR nonempty)
  .prev 25,      -- 26: r1
  .prev 26,      -- 27: r2
  .prev 27,      -- 28: r3
  .prev 28,      -- 29: r4
  .and 26 22,    -- 30: r1 ∧ clq_mc
  .and 25 24,    -- 31: ne_cur ∧ hdel
  .or 30 31,     -- 32: t_45
  .and 29 32,    -- 33: k4_now
  .prev 35,      -- 34: prev found
  .or 34 33,     -- 35: found
  .not 35        -- 36: ¬found
]

-- Part 1: Bitmask algebra for maskOf

lemma testBit_maskOf_aux (l : List ℕ) (p : ℕ → Bool) (acc : ℕ) (t : ℕ) :
    (l.foldl (fun a s => if p s then a ||| (1 <<< s) else a) acc).testBit t =
      (acc.testBit t || (t ∈ l && p t)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases htx : t = x
      · subst htx; simp [hpx]
      · have hbf : (decide (x ≤ t) && (1 : ℕ).testBit (t - x)) = false := by
          by_cases hle : x ≤ t
          · have hne0 : t - x ≠ 0 := by omega
            have h0 : (1 : ℕ).testBit (t - x) = false := by
              have : 2 ≤ 2 ^ (t - x) := Nat.le_self_pow hne0 2
              exact Nat.testBit_lt_two_pow (by omega)
            simp [hle, h0]
          · simp [hle]
        simp [htx, hbf]
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpxf, Bool.false_eq_true, ↓reduceIte]
      by_cases htx : t = x
      · subst htx; simp [hpxf]
      · simp [htx]

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [testBit_maskOf_aux]
  simp [List.mem_range]

lemma maskOf_congr (N : ℕ) (p q : ℕ → Bool) (h : ∀ t < N, p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp [ht]

lemma maskOf_and (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N <;> simp [ht]

lemma maskOf_or (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N <;> simp [ht]

lemma testBit_two_pow_sub_one (N t : ℕ) :
    (2 ^ N - 1).testBit t = decide (t < N) :=
  Nat.testBit_two_pow_sub_one N t

lemma maskOf_not (N : ℕ) (p : ℕ → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, testBit_two_pow_sub_one, testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N <;> simp [ht]

lemma maskOf_const_false (N : ℕ) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t; rw [testBit_maskOf]; simp

lemma maskOf_const_true (N : ℕ) : maskOf N (fun _ => true) = 2 ^ N - 1 := by
  apply Nat.eq_of_testBit_eq
  intro t; rw [testBit_maskOf, testBit_two_pow_sub_one]; simp

lemma setDig_lt_sq (n t a v : ℕ) (ht : t < n ^ 2) (ha : a = 1 ∨ a = 2) (hv : v < n) :
    setDig n t a v < n ^ 2 := by
  have hn : 0 < n := by omega
  rcases ha with rfl | rfl
  · simp only [setDig, dig, Nat.sub_self, pow_zero, Nat.div_one, mul_one]
    have hdm := Nat.div_add_mod t n
    rw [mul_comm] at hdm
    have hdiv : t / n < n := Nat.div_lt_of_lt_mul (by rwa [sq] at ht)
    have hmul : (t / n + 1) * n ≤ n * n := Nat.mul_le_mul_right n hdiv
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [sq]
    omega
  · simp only [setDig, dig, show 2 - 1 = 1 from rfl, pow_one]
    have hdiv : t / n < n := Nat.div_lt_of_lt_mul (by rwa [sq] at ht)
    have hmod_div : (t / n) % n = t / n := Nat.mod_eq_of_lt hdiv
    rw [hmod_div]
    have hdm := Nat.div_add_mod t n
    rw [mul_comm] at hdm
    have hmod : t % n < n := Nat.mod_lt t hn
    have hmul : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n hv
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [sq]
    omega

lemma dig_setDig_1_1 (n t v : ℕ) (_ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 1 v) 1 = v := by
  have hn : 0 < n := by omega
  simp only [dig, setDig, Nat.sub_self, pow_zero, Nat.div_one, mul_one]
  have hdm := Nat.div_add_mod t n
  have hsub : t - t % n + v = v + n * (t / n) := by omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

lemma dig_setDig_1_2 (n t v : ℕ) (_ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 1 v) 2 = dig n t 2 := by
  have hn : 0 < n := by omega
  simp only [dig, setDig, Nat.sub_self, pow_zero, Nat.div_one, mul_one, show 2 - 1 = 1 from rfl, pow_one]
  have hdm := Nat.div_add_mod t n
  have hsub : t - t % n + v = v + n * (t / n) := by omega
  rw [hsub, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, zero_add]

lemma dig_setDig_2_1 (n t v : ℕ) (ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 2 v) 1 = dig n t 1 := by
  have hn : 0 < n := by omega
  simp only [dig, setDig, Nat.sub_self, pow_zero, Nat.div_one, show 2 - 1 = 1 from rfl, pow_one]
  have hdiv : t / n < n := Nat.div_lt_of_lt_mul (by rwa [sq] at ht)
  rw [Nat.mod_eq_of_lt hdiv]
  have hdm := Nat.div_add_mod t n
  have hsub : t - t / n * n + v * n = t % n + n * v := by
    rw [mul_comm (t / n) n, mul_comm v n]; omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_mod]

lemma dig_setDig_2_2 (n t v : ℕ) (ht : t < n ^ 2) (hv : v < n) :
    dig n (setDig n t 2 v) 2 = v := by
  have hn : 0 < n := by omega
  simp only [dig, setDig, show 2 - 1 = 1 from rfl, pow_one]
  have hdiv : t / n < n := Nat.div_lt_of_lt_mul (by rwa [sq] at ht)
  rw [Nat.mod_eq_of_lt hdiv]
  have hdm := Nat.div_add_mod t n
  have hmod : t % n < n := Nat.mod_lt t hn
  have hsub : t - t / n * n + v * n = t % n + n * v := by
    rw [mul_comm (t / n) n, mul_comm v n]; omega
  rw [hsub, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hmod, zero_add, Nat.mod_eq_of_lt hv]

lemma dig_lt (n t a : ℕ) (hn : 0 < n) : dig n t a < n :=
  Nat.mod_lt _ hn

-- Part 2: Exact round-by-round semantics of myRules

def isCliqueWithout (n m : ℕ) (skip : ℕ → Bool) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v =>
    skip u || skip v || (u == v) || adj m u v

def clqStep (n m s : ℕ) : Bool :=
  isCliqueWithout n m (fun u => decide (u = s))

def hdelAt (n m t : ℕ) : Bool :=
  (List.range t).any fun k => clqStep n m k

def hasK4 (n m : ℕ) : Bool :=
  (decide (n = 4) && isCliqueWithout n m (fun _ => false)) ||
  (decide (n = 5) && (List.range 5).any fun w => clqStep n m w)

def foundAt (n m : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 =>
    foundAt n m t ||
      (decide (5 ≤ t + 1 ∧ t + 1 ≤ n + 4) &&
        ((decide (2 ≤ t + 1 ∧ t + 1 ≤ n + 1) && clqStep n m t) ||
         (decide (1 ≤ t + 1 ∧ t + 1 ≤ n) && hdelAt n m (t + 1))))

lemma clqStep_ge (n m s : ℕ) (hs : n ≤ s) :
    clqStep n m s = isCliqueWithout n m (fun _ => false) := by
  unfold clqStep isCliqueWithout
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor <;> intro h u hu v hv
  · have := h u hu v hv
    have h1 : decide (u = s) = false := decide_eq_false (by omega)
    have h2 : decide (v = s) = false := decide_eq_false (by omega)
    simpa [h1, h2] using this
  · have := h u hu v hv
    have h1 : decide (u = s) = false := decide_eq_false (by omega)
    have h2 : decide (v = s) = false := decide_eq_false (by omega)
    simpa [h1, h2] using this

lemma foundAt_eq_hasK4 (n m : ℕ) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) (t : ℕ) (ht : 5 ≤ t) :
    foundAt n m t = hasK4 n m := by
  -- Prove for each concrete n ∈ {1,2,3,4,5} by induction from t = 5
  have h5 : foundAt n m 5 = hasK4 n m := by
    have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hn_cases with rfl | rfl | rfl | rfl | rfl
    · simp [foundAt, hasK4]
    · simp [foundAt, hasK4]
    · simp [foundAt, hasK4]
    · simp [foundAt, hasK4, clqStep_ge 4 m 4 (le_rfl)]
    · have h4z : foundAt 5 m 4 = false := by simp [foundAt]
      rw [foundAt, h4z]
      unfold hasK4 hdelAt
      have ht1 : decide (5 ≤ 4 + 1 ∧ 4 + 1 ≤ 5 + 4) = true := rfl
      have ht2 : decide (2 ≤ 4 + 1 ∧ 4 + 1 ≤ 5 + 1) = true := rfl
      have ht3 : decide (1 ≤ 4 + 1 ∧ 4 + 1 ≤ 5) = true := rfl
      have hf4 : decide (5 = 4) = false := rfl
      have ht5 : decide (5 = 5) = true := rfl
      rw [ht1, ht2, ht3, hf4, ht5]
      simp only [Bool.false_and, Bool.false_or, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range]
      constructor
      · rintro (h | ⟨k, hk, h⟩)
        · exact ⟨4, by omega, h⟩
        · exact ⟨k, hk, h⟩
      · intro h; exact Or.inr h
  have hstep : ∀ k ≥ 5, foundAt n m (k + 1) = foundAt n m k := by
    intro k hk
    simp only [foundAt]
    have hnot5 : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ n) := by omega
    by_cases h4 : n = 5 ∧ k = 5
    · rcases h4 with ⟨rfl, rfl⟩
      rw [decide_eq_false hnot5]
      have ht1 : decide (5 ≤ 5 + 1 ∧ 5 + 1 ≤ 5 + 4) = true := rfl
      have ht2 : decide (2 ≤ 5 + 1 ∧ 5 + 1 ≤ 5 + 1) = true := rfl
      rw [ht1, ht2]
      simp only [Bool.false_and, Bool.or_false, Bool.true_and]
      rw [h5]
      unfold hasK4
      have hf4 : decide (5 = 4) = false := rfl
      have ht5 : decide (5 = 5) = true := rfl
      rw [hf4, ht5]
      simp only [Bool.false_and, Bool.false_or, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range]
      constructor
      · rintro (h | hclq)
        · exact h
        · refine ⟨0, by omega, ?_⟩
          rw [clqStep_ge 5 m 5 (le_rfl)] at hclq
          unfold isCliqueWithout at hclq
          unfold clqStep isCliqueWithout
          simp only [List.all_eq_true, List.mem_range] at hclq ⊢
          intro u hu v hv
          have := hclq u hu v hv
          simp only [Bool.false_or, Bool.or_eq_true] at this ⊢
          rcases this with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      · exact Or.inl
    · have hnot2 : ¬ (2 ≤ k + 1 ∧ k + 1 ≤ n + 1) := by omega
      rw [decide_eq_false hnot5, decide_eq_false hnot2]
      simp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simpa using h5
  | succ d ih =>
    rw [← add_assoc, hstep (5 + d) (by omega)]
    exact ih (by omega)

def stateInv (n m t : ℕ) (s : List ℕ) : Prop :=
  getRel s 11 = maskOf (n ^ 2) (fun idx => decide (dig n idx 1 < t)) ∧
  getRel s 24 = maskOf (n ^ 2) (fun _ => hdelAt n m t) ∧
  getRel s 25 = maskOf (n ^ 2) (fun _ => decide (1 ≤ t ∧ t ≤ n)) ∧
  getRel s 26 = maskOf (n ^ 2) (fun _ => decide (2 ≤ t ∧ t ≤ n + 1)) ∧
  getRel s 27 = maskOf (n ^ 2) (fun _ => decide (3 ≤ t ∧ t ≤ n + 2)) ∧
  getRel s 28 = maskOf (n ^ 2) (fun _ => decide (4 ≤ t ∧ t ≤ n + 3)) ∧
  getRel s 35 = maskOf (n ^ 2) (fun _ => foundAt n m t)

lemma stateInv_zero (n m : ℕ) :
    stateInv n m 0 (myRules.map fun _ => 0) := by
  have hget : ∀ i, getRel (myRules.map fun _ => 0) i = 0 := by
    intro i
    unfold getRel
    rw [List.getD_eq_getElem?_getD]
    cases h : (myRules.map fun _ => 0)[i - 1]? with
    | none => rfl
    | some v =>
      have hv := List.mem_of_getElem? h
      simp at hv
      exact hv.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [hget]; symm
  · exact (maskOf_congr _ _ (fun _ => false) (fun _ _ => by simp)).trans (maskOf_const_false _)
  · exact (maskOf_congr _ _ (fun _ => false) (fun _ _ => by simp [hdelAt])).trans (maskOf_const_false _)
  · exact (maskOf_congr _ _ (fun _ => false) (fun _ _ => by simp)).trans (maskOf_const_false _)
  · exact (maskOf_congr _ _ (fun _ => false) (fun _ _ => by simp)).trans (maskOf_const_false _)
  · exact (maskOf_congr _ _ (fun _ => false) (fun _ _ => by simp)).trans (maskOf_const_false _)
  · exact (maskOf_congr _ _ (fun _ => false) (fun _ _ => by simp)).trans (maskOf_const_false _)
  · exact (maskOf_congr _ _ (fun _ => false) (fun _ _ => by simp [foundAt])).trans (maskOf_const_false _)

lemma maskOf_ex_1 (n : ℕ) (p : ℕ → Bool) :
    evalRule n 2 0 [] [maskOf (n ^ 2) p] (.ex 1 1) =
      maskOf (n ^ 2) (fun idx => (List.range n).any fun v => p (setDig n idx 1 v)) := by
  simp only [evalRule, getRel, Nat.sub_self, List.getD_cons_zero]
  refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨v, hv, h⟩
  · rw [testBit_maskOf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨v, hv, h.2⟩
  · refine ⟨v, hv, ?_⟩
    rw [testBit_maskOf, decide_eq_true (setDig_lt_sq n idx 1 v hidx (Or.inl rfl) hv), Bool.true_and]
    exact h

lemma maskOf_ex_2 (n : ℕ) (p : ℕ → Bool) :
    evalRule n 2 0 [] [maskOf (n ^ 2) p] (.ex 2 1) =
      maskOf (n ^ 2) (fun idx => (List.range n).any fun v => p (setDig n idx 2 v)) := by
  simp only [evalRule, getRel, Nat.sub_self, List.getD_cons_zero]
  refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨v, hv, h⟩
  · rw [testBit_maskOf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨v, hv, h.2⟩
  · refine ⟨v, hv, ?_⟩
    rw [testBit_maskOf, decide_eq_true (setDig_lt_sq n idx 2 v hidx (Or.inr rfl) hv), Bool.true_and]
    exact h

lemma ex_maskOf_eq (n a : ℕ) (ha : a = 1 ∨ a = 2) (p : ℕ → Bool) :
    maskOf (n ^ 2) (fun idx => (List.range n).any fun v => (maskOf (n ^ 2) p).testBit (setDig n idx a v)) =
      maskOf (n ^ 2) (fun idx => (List.range n).any fun v => p (setDig n idx a v)) := by
  refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨v, hv, h⟩
  · rw [testBit_maskOf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨v, hv, h.2⟩
  · refine ⟨v, hv, ?_⟩
    rw [testBit_maskOf, decide_eq_true (setDig_lt_sq n idx a v hidx ha hv), Bool.true_and]
    exact h

lemma round_step (n m t : ℕ) (hn : 0 < n) (prv : List ℕ) (hinv : stateInv n m t prv) :
    stateInv n m (t + 1) (round n 2 m myRules prv) ∧
    getRel (round n 2 m myRules prv) 36 = maskOf (n ^ 2) (fun _ => !(foundAt n m (t + 1))) := by
  obtain ⟨h11, h24, h25, h26, h27, h28, h35⟩ := hinv
  -- Compute each of the 36 rules step by step
  let v1 := maskOf (n ^ 2) (fun idx => decide (dig n idx 1 < t))
  let v2 := maskOf (n ^ 2) (fun idx => !decide (dig n idx 1 < t))
  let v3 := maskOf (n ^ 2) (fun idx => dig n idx 1 == dig n idx 2)
  let v4 := maskOf (n ^ 2) (fun idx => !decide (dig n idx 1 < t) && (dig n idx 1 == dig n idx 2))
  let v5 := maskOf (n ^ 2) (fun idx => !decide (dig n idx 2 < t))
  let v6 := maskOf (n ^ 2) (fun idx => decide (dig n idx 2 < dig n idx 1))
  let v7 := maskOf (n ^ 2) (fun idx => !decide (dig n idx 2 < t) && decide (dig n idx 2 < dig n idx 1))
  let v8 := maskOf (n ^ 2) (fun idx => decide (t < dig n idx 1))
  let v9 := maskOf (n ^ 2) (fun idx => !decide (t < dig n idx 1))
  let v10 := maskOf (n ^ 2) (fun idx => decide (dig n idx 1 = t))
  let v11 := maskOf (n ^ 2) (fun idx => decide (dig n idx 1 < t + 1))
  let v12 := maskOf (n ^ 2) (fun idx => adj m (dig n idx 1) (dig n idx 2))
  let v13 := maskOf (n ^ 2) (fun idx => (dig n idx 1 == dig n idx 2) || adj m (dig n idx 1) (dig n idx 2))
  let v14 := maskOf (n ^ 2) (fun idx => !((dig n idx 1 == dig n idx 2) || adj m (dig n idx 1) (dig n idx 2)))
  let v15 := maskOf (n ^ 2) (fun idx => decide (dig n idx 1 = t) && (dig n idx 1 == dig n idx 2))
  let v16 := maskOf (n ^ 2) (fun idx => decide (dig n idx 2 = t))
  let v17 := maskOf (n ^ 2) (fun idx => decide (dig n idx 1 = t) || decide (dig n idx 2 = t))
  let v18 := maskOf (n ^ 2) (fun idx => !(decide (dig n idx 1 = t) || decide (dig n idx 2 = t)))
  let v19 := maskOf (n ^ 2) (fun idx => !((dig n idx 1 == dig n idx 2) || adj m (dig n idx 1) (dig n idx 2)) && !(decide (dig n idx 1 = t) || decide (dig n idx 2 = t)))
  let v20 := maskOf (n ^ 2) (fun idx => (List.range n).any fun u => !((u == dig n idx 2) || adj m u (dig n idx 2)) && !(decide (u = t) || decide (dig n idx 2 = t)))
  let v21 := maskOf (n ^ 2) (fun _ => !clqStep n m t)
  let v22 := maskOf (n ^ 2) (fun _ => clqStep n m t)
  let v23 := maskOf (n ^ 2) (fun _ => hdelAt n m t)
  let v24 := maskOf (n ^ 2) (fun _ => hdelAt n m (t + 1))
  let v25 := maskOf (n ^ 2) (fun _ => decide (1 ≤ t + 1 ∧ t + 1 ≤ n))
  let v26 := maskOf (n ^ 2) (fun _ => decide (2 ≤ t + 1 ∧ t + 1 ≤ n + 1))
  let v27 := maskOf (n ^ 2) (fun _ => decide (3 ≤ t + 1 ∧ t + 1 ≤ n + 2))
  let v28 := maskOf (n ^ 2) (fun _ => decide (4 ≤ t + 1 ∧ t + 1 ≤ n + 3))
  let v29 := maskOf (n ^ 2) (fun _ => decide (5 ≤ t + 1 ∧ t + 1 ≤ n + 4))
  let v30 := maskOf (n ^ 2) (fun _ => decide (2 ≤ t + 1 ∧ t + 1 ≤ n + 1) && clqStep n m t)
  let v31 := maskOf (n ^ 2) (fun _ => decide (1 ≤ t + 1 ∧ t + 1 ≤ n) && hdelAt n m (t + 1))
  let v32 := maskOf (n ^ 2) (fun _ => (decide (2 ≤ t + 1 ∧ t + 1 ≤ n + 1) && clqStep n m t) || (decide (1 ≤ t + 1 ∧ t + 1 ≤ n) && hdelAt n m (t + 1)))
  let v33 := maskOf (n ^ 2) (fun _ => decide (5 ≤ t + 1 ∧ t + 1 ≤ n + 4) && ((decide (2 ≤ t + 1 ∧ t + 1 ≤ n + 1) && clqStep n m t) || (decide (1 ≤ t + 1 ∧ t + 1 ≤ n) && hdelAt n m (t + 1))))
  let v34 := maskOf (n ^ 2) (fun _ => foundAt n m t)
  let v35 := maskOf (n ^ 2) (fun _ => foundAt n m (t + 1))
  let v36 := maskOf (n ^ 2) (fun _ => !(foundAt n m (t + 1)))
  -- Prove the 7 non-trivial mask equalities
  have he5 : maskOf (n ^ 2) (fun idx => (List.range n).any fun v => v4.testBit (setDig n idx 1 v)) = v5 := by
    rw [ex_maskOf_eq n 1 (Or.inl rfl)]
    refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq]
    constructor
    · rintro ⟨v, hv, hlt, heq⟩
      rw [dig_setDig_1_1 n idx v hidx hv] at hlt heq
      rw [dig_setDig_1_2 n idx v hidx hv] at heq
      rwa [heq] at hlt
    · intro hlt
      refine ⟨dig n idx 2, dig_lt n idx 2 hn, ?_⟩
      rw [dig_setDig_1_1 n idx _ hidx (dig_lt n idx 2 hn), dig_setDig_1_2 n idx _ hidx (dig_lt n idx 2 hn)]
      exact ⟨hlt, rfl⟩
  have he8 : maskOf (n ^ 2) (fun idx => (List.range n).any fun v => v7.testBit (setDig n idx 2 v)) = v8 := by
    rw [ex_maskOf_eq n 2 (Or.inr rfl)]
    refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      rw [dig_setDig_2_2 n idx v hidx hv] at h1 h2
      rw [dig_setDig_2_1 n idx v hidx hv] at h2
      omega
    · intro hlt
      have ht_lt : t < n := lt_trans hlt (dig_lt n idx 1 hn)
      refine ⟨t, ht_lt, ?_⟩
      rw [dig_setDig_2_2 n idx t hidx ht_lt, dig_setDig_2_1 n idx t hidx ht_lt]
      omega
  have he10 : v2 &&& v9 = v10 := by
    rw [maskOf_and]
    refine maskOf_congr (n ^ 2) _ _ fun idx _ => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have he11 : v1 ||| v10 = v11 := by
    rw [maskOf_or]
    refine maskOf_congr (n ^ 2) _ _ fun idx _ => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have he16 : maskOf (n ^ 2) (fun idx => (List.range n).any fun v => v15.testBit (setDig n idx 1 v)) = v16 := by
    rw [ex_maskOf_eq n 1 (Or.inl rfl)]
    refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      rw [dig_setDig_1_1 n idx v hidx hv] at h1 h2
      rw [dig_setDig_1_2 n idx v hidx hv] at h2
      omega
    · intro heq
      refine ⟨dig n idx 2, dig_lt n idx 2 hn, ?_⟩
      rw [dig_setDig_1_1 n idx _ hidx (dig_lt n idx 2 hn), dig_setDig_1_2 n idx _ hidx (dig_lt n idx 2 hn)]
      exact ⟨heq, rfl⟩
  have he20 : maskOf (n ^ 2) (fun idx => (List.range n).any fun v => v19.testBit (setDig n idx 1 v)) = v20 := by
    rw [ex_maskOf_eq n 1 (Or.inl rfl)]
    refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    constructor <;> rintro ⟨u, hu, h⟩
    · rw [dig_setDig_1_1 n idx u hidx hu, dig_setDig_1_2 n idx u hidx hu] at h
      exact ⟨u, hu, h⟩
    · refine ⟨u, hu, ?_⟩
      rwa [dig_setDig_1_1 n idx u hidx hu, dig_setDig_1_2 n idx u hidx hu]
  have he21 : maskOf (n ^ 2) (fun idx => (List.range n).any fun v => v20.testBit (setDig n idx 2 v)) = v21 := by
    rw [ex_maskOf_eq n 2 (Or.inr rfl)]
    refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    simp only [clqStep, isCliqueWithout, List.any_eq_true, List.mem_range,
      List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, u, hu, h1, h2⟩ hall
      rw [dig_setDig_2_2 n idx v hidx hv] at h1 h2
      have h3 := hall u hu v hv
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h1 h2
      rcases h3 with ((h_ut | h_vt) | h_uv) | h_adj
      · exact h2.1 h_ut
      · exact h2.2 h_vt
      · exact h1.1 h_uv
      · rw [h_adj] at h1; exact Bool.noConfusion h1.2
    · intro hnot
      by_contra hnone
      apply hnot
      intro u hu v hv
      by_contra hbad
      apply hnone
      refine ⟨v, hv, u, hu, ?_⟩
      rw [dig_setDig_2_2 n idx v hidx hv]
      simp only [not_or] at hbad
      have hbad1 : u ≠ t := hbad.1.1.1
      have hbad2 : v ≠ t := hbad.1.1.2
      have hbad3 : u ≠ v := hbad.1.2
      have hbad4 : adj m u v = false := Bool.eq_false_iff.mpr hbad.2
      simp [hbad1, hbad2, hbad3, hbad4]
  have he24 : v23 ||| v22 = v24 := by
    rw [maskOf_or]
    refine maskOf_congr (n ^ 2) _ _ fun _ _ => ?_
    simp [hdelAt, List.range_succ, List.any_append]
  have he25 : maskOf (n ^ 2) (fun idx => (List.range n).any fun v => v10.testBit (setDig n idx 1 v)) = v25 := by
    rw [ex_maskOf_eq n 1 (Or.inl rfl)]
    refine maskOf_congr (n ^ 2) _ _ fun idx hidx => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [dig_setDig_1_1 n idx v hidx hv] at h
      omega
    · intro hle
      refine ⟨t, by omega, ?_⟩
      rw [dig_setDig_1_1 n idx t hidx (by omega)]
  have h26' : getRel prv 25 = v26 := by
    rw [h25]; refine maskOf_congr (n ^ 2) _ _ fun _ _ => by apply Bool.eq_iff_iff.mpr; simp
  have h27' : getRel prv 26 = v27 := by
    rw [h26]; refine maskOf_congr (n ^ 2) _ _ fun _ _ => by apply Bool.eq_iff_iff.mpr; simp
  have h28' : getRel prv 27 = v28 := by
    rw [h27]; refine maskOf_congr (n ^ 2) _ _ fun _ _ => by apply Bool.eq_iff_iff.mpr; simp
  have h29' : getRel prv 28 = v29 := by
    rw [h28]; refine maskOf_congr (n ^ 2) _ _ fun _ _ => by apply Bool.eq_iff_iff.mpr; simp
  have hround_eq : UniformTemplate.round n 2 m myRules prv =
      [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18,
       v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36] := by
    have hstep_fold : ∀ (cur : List ℕ) (r : Rule) (rs : List Rule) (val : ℕ),
        evalRule n 2 m prv cur r = val →
        List.foldl (fun c x => c ++ [evalRule n 2 m prv c x]) cur (r :: rs) =
        List.foldl (fun c x => c ++ [evalRule n 2 m prv c x]) (cur ++ [val]) rs := by
      intro cur r rs val h; simp only [List.foldl_cons, h]
    unfold UniformTemplate.round myRules
    rw [hstep_fold _ _ _ v1 (by simp only [evalRule, h11]; rfl)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v2 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_not _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v3 rfl]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v4 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v5 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he5)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v6 rfl]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v7 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v8 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he8)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v9 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_not _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v10 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he10)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v11 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he11)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v12 rfl]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v13 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_or _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v14 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_not _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v15 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v16 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he16)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v17 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_or _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v18 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_not _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v19 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v20 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he20)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v21 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he21)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v22 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; rw [maskOf_not]; simp only [Bool.not_not]; rfl)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v23 (by simp only [evalRule, h24]; rfl)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v24 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he24)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v25 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact he25)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v26 (by simp only [evalRule, h26'])]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v27 (by simp only [evalRule, h27'])]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v28 (by simp only [evalRule, h28'])]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v29 (by simp only [evalRule, h29'])]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v30 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v31 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v32 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_or _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v33 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_and _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v34 (by simp only [evalRule, h35]; rfl)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v35 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_or _ _ _)]; simp only [List.nil_append, List.cons_append]
    rw [hstep_fold _ _ _ v36 (by simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]; exact maskOf_not _ _)]; simp only [List.nil_append, List.cons_append]
    rfl
  rw [hround_eq]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

lemma iter_stateInv (n m : ℕ) (hn : 0 < n) (k : ℕ) :
    stateInv n m k (iter n 2 m myRules k (myRules.map fun _ => 0)) ∧
    (0 < k → getRel (iter n 2 m myRules k (myRules.map fun _ => 0)) 36 =
      maskOf (n ^ 2) (fun _ => !(foundAt n m k))) := by
  have hgen : ∀ (k t : ℕ) (s : List ℕ), stateInv n m t s →
      stateInv n m (t + k) (iter n 2 m myRules k s) ∧
      (0 < k → getRel (iter n 2 m myRules k s) 36 = maskOf (n ^ 2) (fun _ => !(foundAt n m (t + k)))) := by
    intro k
    induction k with
    | zero =>
      intro t s hs
      exact ⟨hs, fun h => absurd h (Nat.lt_irrefl 0)⟩
    | succ k ih =>
      intro t s hs
      simp only [iter]
      obtain ⟨hstep, h36⟩ := round_step n m t hn s hs
      obtain ⟨hinv', h36'⟩ := ih (t + 1) (round n 2 m myRules s) hstep
      have hadd : t + 1 + k = t + (k + 1) := by omega
      rw [hadd] at hinv' h36'
      refine ⟨hinv', fun _ => ?_⟩
      cases k with
      | zero => simpa [iter] using h36
      | succ k' => exact h36' (Nat.succ_pos k')
  simpa using hgen k 0 (myRules.map fun _ => 0) (stateInv_zero n m)

lemma answer_eq_noK4 (n m : ℕ) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    answer n 2 m myRules = !hasK4 n m := by
  unfold answer
  have hlen : myRules.length = 36 := rfl
  rw [hlen]
  have hpos : 0 < 36 * n ^ 2 := by positivity
  have hge5 : 5 ≤ 36 * n ^ 2 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn1
    omega
  have h36 := (iter_stateInv n m hn1 (36 * n ^ 2)).2 hpos
  dsimp only
  rw [h36, foundAt_eq_hasK4 n m hn1 hn5 _ hge5]
  cases hk : hasK4 n m
  · simp [maskOf_const_true]
  · simp [maskOf_const_false]
    have : 0 < 2 ^ (n ^ 2) - 1 := by
      have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn1
      have h2 : 2 ≤ 2 ^ (n ^ 2) := Nat.le_self_pow (by omega) 2
      omega
    omega

-- Part 3: threeCol n m = !hasK4 n m for 1 <= n <= 5

lemma adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

lemma dig_encode3 (n : ℕ) (col : ℕ → ℕ) (hcol : ∀ i < n, col i < 3) :
    ∃ c < 3 ^ n, ∀ i < n, dig 3 c (i + 1) = col i := by
  induction n with
  | zero => exact ⟨0, by simp, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c, hc, hdig⟩ := ih (fun i hi => hcol i (by omega))
    refine ⟨c + col n * 3 ^ n, ?_, fun i hi => ?_⟩
    · have : col n ≤ 2 := by have := hcol n (by omega); omega
      have : (col n + 1) * 3 ^ n ≤ 3 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [pow_succ']
      omega
    · unfold dig
      simp only [Nat.add_sub_cancel]
      by_cases hin : i = n
      · subst hin
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add,
          Nat.mod_eq_of_lt (hcol i (by omega))]
      · have hilt : i < n := by omega
        have hpow : 3 ^ n = 3 ^ i * 3 ^ (n - i) := by rw [← pow_add]; congr 1; omega
        have hpow2 : 3 ^ (n - i) = 3 * 3 ^ (n - i - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow, ← mul_assoc, mul_comm (col n) (3 ^ i), mul_assoc,
          Nat.add_mul_div_left _ _ (by positivity), hpow2, ← mul_assoc, mul_comm (col n) 3, mul_assoc,
          Nat.add_mul_mod_self_left]
        exact hdig i hilt

lemma threeCol_of_coloring (n m : ℕ) (col : ℕ → ℕ)
    (hcol : ∀ i < n, col i < 3)
    (hvalid : ∀ u < n, ∀ v < n, adj m u v = true → col u ≠ col v) :
    threeCol n m = true := by
  obtain ⟨c, hc, hdig⟩ := dig_encode3 n col hcol
  unfold threeCol
  rw [List.any_eq_true]
  refine ⟨c, List.mem_range.mpr hc, ?_⟩
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  intro u hu v hv
  by_cases hadj : adj m u v = true
  · right
    rw [hdig u hu, hdig v hv]
    exact hvalid u hu v hv hadj
  · left; exact Bool.eq_false_iff.mpr hadj

lemma not_threeCol_of_clique4 (n m : ℕ) (a b c d : ℕ)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (hab : adj m a b = true) (hac : adj m a c = true) (had : adj m a d = true)
    (hbc : adj m b c = true) (hbd : adj m b d = true) (hcd : adj m c d = true) :
    threeCol n m = false := by
  apply Bool.eq_false_iff.mpr
  unfold threeCol
  intro h
  rw [List.any_eq_true] at h
  obtain ⟨col, _, hok⟩ := h
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne] at hok
  have h1 : dig 3 col (a + 1) ≠ dig 3 col (b + 1) := by have := hok a ha b hb; simp [hab] at this; exact this
  have h2 : dig 3 col (a + 1) ≠ dig 3 col (c + 1) := by have := hok a ha c hc; simp [hac] at this; exact this
  have h3 : dig 3 col (a + 1) ≠ dig 3 col (d + 1) := by have := hok a ha d hd; simp [had] at this; exact this
  have h4 : dig 3 col (b + 1) ≠ dig 3 col (c + 1) := by have := hok b hb c hc; simp [hbc] at this; exact this
  have h5 : dig 3 col (b + 1) ≠ dig 3 col (d + 1) := by have := hok b hb d hd; simp [hbd] at this; exact this
  have h6 : dig 3 col (c + 1) ≠ dig 3 col (d + 1) := by have := hok c hc d hd; simp [hcd] at this; exact this
  have ba : dig 3 col (a + 1) < 3 := dig_lt 3 col (a + 1) (by omega)
  have bb : dig 3 col (b + 1) < 3 := dig_lt 3 col (b + 1) (by omega)
  have bc : dig 3 col (c + 1) < 3 := dig_lt 3 col (c + 1) (by omega)
  have bd : dig 3 col (d + 1) < 3 := dig_lt 3 col (d + 1) (by omega)
  omega

lemma threeCol_eq_noK4 (n m : ℕ) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    threeCol n m = !hasK4 n m := by
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl
  · simp only [hasK4]; exact threeCol_of_coloring 1 m (fun i => i) (fun i hi => by omega) (fun u hu v hv h => by intro heq; subst heq; unfold adj at h; simp at h)
  · simp only [hasK4]; exact threeCol_of_coloring 2 m (fun i => i) (fun i hi => by omega) (fun u hu v hv h => by intro heq; subst heq; unfold adj at h; simp at h)
  · simp only [hasK4]; exact threeCol_of_coloring 3 m (fun i => i) (fun i hi => by omega) (fun u hu v hv h => by intro heq; subst heq; unfold adj at h; simp at h)
  · -- n = 4
    by_cases hclq : isCliqueWithout 4 m (fun _ => false) = true
    · have hk4 : hasK4 4 m = true := by simp [hasK4, hclq]
      rw [hk4, Bool.not_true]
      unfold isCliqueWithout at hclq
      simp only [List.all_eq_true, List.mem_range, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hclq
      exact not_threeCol_of_clique4 4 m 0 1 2 3 (by omega) (by omega) (by omega) (by omega)
        ((hclq 0 (by omega) 1 (by omega)).resolve_left (by omega))
        ((hclq 0 (by omega) 2 (by omega)).resolve_left (by omega))
        ((hclq 0 (by omega) 3 (by omega)).resolve_left (by omega))
        ((hclq 1 (by omega) 2 (by omega)).resolve_left (by omega))
        ((hclq 1 (by omega) 3 (by omega)).resolve_left (by omega))
        ((hclq 2 (by omega) 3 (by omega)).resolve_left (by omega))
    · have hk4 : hasK4 4 m = false := by simp [hasK4, Bool.eq_false_iff.mpr hclq]
      rw [hk4, Bool.not_false]
      unfold isCliqueWithout at hclq
      simp only [List.all_eq_true, List.mem_range, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
        not_forall, not_or] at hclq
      obtain ⟨a, ha, b, hb, hab_ne, hab_na⟩ := hclq
      have hab_f : adj m a b = false := Bool.eq_false_iff.mpr hab_na
      have hba_f : adj m b a = false := by rwa [adj_symm]
      have hex : ∃ c d : Fin 4, c.val ≠ a ∧ c.val ≠ b ∧ d.val ≠ a ∧ d.val ≠ b ∧ c.val ≠ d.val ∧
          ∀ u < 4, u = a ∨ u = b ∨ u = c.val ∨ u = d.val := by
        have hfin : ∀ x y : Fin 4, x ≠ y → ∃ c d : Fin 4, c ≠ x ∧ c ≠ y ∧ d ≠ x ∧ d ≠ y ∧ c ≠ d ∧
            ∀ u : Fin 4, u = x ∨ u = y ∨ u = c ∨ u = d := by decide
        obtain ⟨c, d, h1, h2, h3, h4, h5, hall⟩ := hfin ⟨a, ha⟩ ⟨b, hb⟩ (by intro h; exact hab_ne (congrArg Fin.val h))
        refine ⟨c, d, fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h), fun h => h3 (Fin.ext h), fun h => h4 (Fin.ext h), fun h => h5 (Fin.ext h), fun u hu => ?_⟩
        rcases hall ⟨u, hu⟩ with h | h | h | h
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (Or.inl (congrArg Fin.val h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val h)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val h)))
      obtain ⟨⟨c, hc⟩, ⟨d, hd⟩, hca, hcb, hda, hdb, hcd, hall4⟩ := hex
      refine threeCol_of_coloring 4 m (fun i => if i = a ∨ i = b then 0 else if i = c then 1 else 2) ?_ ?_
      · intro i _; split_ifs <;> omega
      · intro u hu v hv hadj
        have huv : u ≠ v := by intro heq; unfold adj at hadj; simp [heq] at hadj
        by_cases hu0 : u = a ∨ u = b <;> by_cases hv0 : v = a ∨ v = b
        · rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
          · exact absurd rfl huv
          · rw [hab_f] at hadj; simp at hadj
          · rw [hba_f] at hadj; simp at hadj
          · exact absurd rfl huv
        · rw [if_pos hu0, if_neg hv0]; split_ifs <;> omega
        · rw [if_neg hu0, if_pos hv0]; split_ifs <;> omega
        · by_cases huc : u = c <;> by_cases hvc : v = c
          · exact absurd (huc.trans hvc.symm) huv
          · rw [if_neg hu0, if_neg hv0, if_pos huc, if_neg hvc]; omega
          · rw [if_neg hu0, if_neg hv0, if_neg huc, if_pos hvc]; omega
          · have hu_eq : u = d := by
              rcases hall4 u hu with h | h | h | h
              · exact absurd (Or.inl h) hu0
              · exact absurd (Or.inr h) hu0
              · exact absurd h huc
              · exact h
            have hv_eq : v = d := by
              rcases hall4 v hv with h | h | h | h
              · exact absurd (Or.inl h) hv0
              · exact absurd (Or.inr h) hv0
              · exact absurd h hvc
              · exact h
            exact absurd (hu_eq.trans hv_eq.symm) huv
  · -- n = 5
    by_cases hclq : ((List.range 5).any fun w => clqStep 5 m w) = true
    · have hk4 : hasK4 5 m = true := by simp [hasK4, hclq]
      rw [hk4, Bool.not_true]
      rw [List.any_eq_true] at hclq
      obtain ⟨w, hw, hcw⟩ := hclq
      rw [List.mem_range] at hw
      unfold clqStep isCliqueWithout at hcw
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcw
      have hex : ∃ a b c d : Fin 5,
          a.val ≠ w ∧ b.val ≠ w ∧ c.val ≠ w ∧ d.val ≠ w ∧
          a.val ≠ b.val ∧ a.val ≠ c.val ∧ a.val ≠ d.val ∧ b.val ≠ c.val ∧ b.val ≠ d.val ∧ c.val ≠ d.val := by
        have hfin : ∀ w0 : Fin 5, ∃ a b c d : Fin 5,
            a ≠ w0 ∧ b ≠ w0 ∧ c ≠ w0 ∧ d ≠ w0 ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by decide
        obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hfin ⟨w, hw⟩
        exact ⟨a, b, c, d, fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h), fun h => h3 (Fin.ext h), fun h => h4 (Fin.ext h),
          fun h => h5 (Fin.ext h), fun h => h6 (Fin.ext h), fun h => h7 (Fin.ext h), fun h => h8 (Fin.ext h),
          fun h => h9 (Fin.ext h), fun h => h10 (Fin.ext h)⟩
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, haw, hbw, hcw', hdw, hab, hac, had, hbc, hbd, hcd⟩ := hex
      have hget : ∀ u v, u < 5 → v < 5 → u ≠ w → v ≠ w → u ≠ v → adj m u v = true := by
        intro u v hu hv huw hvw huv
        have h1 := hcw u hu v hv
        rcases h1 with ((h | h) | h) | h
        · exact absurd h huw
        · exact absurd h hvw
        · exact absurd h huv
        · exact h
      exact not_threeCol_of_clique4 5 m a b c d ha hb hc hd
        (hget a b ha hb haw hbw hab) (hget a c ha hc haw hcw' hac) (hget a d ha hd haw hdw had)
        (hget b c hb hc hbw hcw' hbc) (hget b d hb hd hbw hdw hbd) (hget c d hc hd hcw' hdw hcd)
    · have hk4 : hasK4 5 m = false := by simp [hasK4, Bool.eq_false_iff.mpr hclq]
      rw [hk4, Bool.not_false]
      have hno : ∀ w < 5, ∃ u < 5, ∃ v < 5, u ≠ w ∧ v ≠ w ∧ u ≠ v ∧ adj m u v = false := by
        intro w hw
        have hnotw : clqStep 5 m w = false := by
          by_contra h1
          have h2 : clqStep 5 m w = true := by cases hc : clqStep 5 m w <;> simp_all
          apply hclq
          rw [List.any_eq_true]
          exact ⟨w, List.mem_range.mpr hw, h2⟩
        unfold clqStep isCliqueWithout at hnotw
        have hne : ¬ ((List.range 5).all fun u => (List.range 5).all fun v =>
            decide (u = w) || decide (v = w) || (u == v) || adj m u v) = true := by
          rw [hnotw]; decide
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
          not_forall, not_or] at hne
        obtain ⟨u, hu, v, hv, ⟨⟨huw, hvw⟩, huv⟩, hna⟩ := hne
        exact ⟨u, hu, v, hv, huw, hvw, huv, Bool.eq_false_iff.mpr hna⟩
      obtain ⟨a, ha, b, hb, _, _, hab_ne, hab_f⟩ := hno 0 (by omega)
      have hex3 : ∃ c d e : Fin 5,
          c.val ≠ a ∧ c.val ≠ b ∧ d.val ≠ a ∧ d.val ≠ b ∧ e.val ≠ a ∧ e.val ≠ b ∧
          c.val ≠ d.val ∧ c.val ≠ e.val ∧ d.val ≠ e.val ∧
          ∀ u < 5, u = a ∨ u = b ∨ u = c.val ∨ u = d.val ∨ u = e.val := by
        have hfin : ∀ x y : Fin 5, x ≠ y →
            ∃ c d e : Fin 5, c ≠ x ∧ c ≠ y ∧ d ≠ x ∧ d ≠ y ∧ e ≠ x ∧ e ≠ y ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
              ∀ u : Fin 5, u = x ∨ u = y ∨ u = c ∨ u = d ∨ u = e := by decide
        obtain ⟨c, d, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, hall⟩ := hfin ⟨a, ha⟩ ⟨b, hb⟩ (by intro h; exact hab_ne (congrArg Fin.val h))
        refine ⟨c, d, e, fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h), fun h => h3 (Fin.ext h),
          fun h => h4 (Fin.ext h), fun h => h5 (Fin.ext h), fun h => h6 (Fin.ext h),
          fun h => h7 (Fin.ext h), fun h => h8 (Fin.ext h), fun h => h9 (Fin.ext h), fun u hu => ?_⟩
        rcases hall ⟨u, hu⟩ with h | h | h | h | h
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (Or.inl (congrArg Fin.val h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Fin.val h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg Fin.val h))))
      obtain ⟨⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩, hca, hcb, hda, hdb, hea, heb, hcd, hce, hde, hall5⟩ := hex3
      have hcol_2pairs : ∀ x1 x2 y1 y2 z,
          x1 < 5 → x2 < 5 → y1 < 5 → y2 < 5 → z < 5 →
          adj m x1 x2 = false → adj m y1 y2 = false →
          (∀ u < 5, u = x1 ∨ u = x2 ∨ u = y1 ∨ u = y2 ∨ u = z) →
          x1 ≠ y1 → x1 ≠ y2 → x1 ≠ z → x2 ≠ y1 → x2 ≠ y2 → x2 ≠ z → y1 ≠ z → y2 ≠ z →
          threeCol 5 m = true := by
        intro x1 x2 y1 y2 z _ _ _ _ _ hx hy hall _ _ _ _ _ _ _ _
        refine threeCol_of_coloring 5 m (fun i => if i = x1 ∨ i = x2 then 0 else if i = y1 ∨ i = y2 then 1 else 2) ?_ ?_
        · intro i _; split_ifs <;> omega
        · intro u hu v hv hadj
          have huv : u ≠ v := by intro h; unfold adj at hadj; simp [h] at hadj
          have hxs : adj m x2 x1 = false := by rwa [adj_symm]
          have hys : adj m y2 y1 = false := by rwa [adj_symm]
          by_cases hu0 : u = x1 ∨ u = x2 <;> by_cases hv0 : v = x1 ∨ v = x2
          · rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
            · exact absurd rfl huv
            · rw [hx] at hadj; simp at hadj
            · rw [hxs] at hadj; simp at hadj
            · exact absurd rfl huv
          · rw [if_pos hu0, if_neg hv0]; split_ifs <;> omega
          · rw [if_neg hu0, if_pos hv0]; split_ifs <;> omega
          · by_cases hu1 : u = y1 ∨ u = y2 <;> by_cases hv1 : v = y1 ∨ v = y2
            · rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
              · exact absurd rfl huv
              · rw [hy] at hadj; simp at hadj
              · rw [hys] at hadj; simp at hadj
              · exact absurd rfl huv
            · rw [if_neg hu0, if_neg hv0, if_pos hu1, if_neg hv1]; omega
            · rw [if_neg hu0, if_neg hv0, if_neg hu1, if_pos hv1]; omega
            · have huz : u = z := by rcases hall u hu with h | h | h | h | h <;> first | exact h | exact absurd (Or.inl h) hu0 | exact absurd (Or.inr h) hu0 | exact absurd (Or.inl h) hu1 | exact absurd (Or.inr h) hu1
              have hvz : v = z := by rcases hall v hv with h | h | h | h | h <;> first | exact h | exact absurd (Or.inl h) hv0 | exact absurd (Or.inr h) hv0 | exact absurd (Or.inl h) hv1 | exact absurd (Or.inr h) hv1
              exact absurd (huz.trans hvz.symm) huv
      have hcol_ind3 : ∀ x1 x2 x3 y z,
          adj m x1 x2 = false → adj m x1 x3 = false → adj m x2 x3 = false →
          (∀ u < 5, u = x1 ∨ u = x2 ∨ u = x3 ∨ u = y ∨ u = z) →
          x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → y ≠ z →
          threeCol 5 m = true := by
        intro x1 x2 x3 y z h12 h13 h23 hall _ _ _ _ _ _ _
        refine threeCol_of_coloring 5 m (fun i => if i = x1 ∨ i = x2 ∨ i = x3 then 0 else if i = y then 1 else 2) ?_ ?_
        · intro i _; split_ifs <;> omega
        · intro u hu v hv hadj
          have huv : u ≠ v := by intro h; unfold adj at hadj; simp [h] at hadj
          have h21 : adj m x2 x1 = false := by rwa [adj_symm]
          have h31 : adj m x3 x1 = false := by rwa [adj_symm]
          have h32 : adj m x3 x2 = false := by rwa [adj_symm]
          by_cases hu0 : u = x1 ∨ u = x2 ∨ u = x3 <;> by_cases hv0 : v = x1 ∨ v = x2 ∨ v = x3
          · rcases hu0 with rfl | rfl | rfl <;> rcases hv0 with rfl | rfl | rfl <;>
              first | exact absurd rfl huv | (rw [h12] at hadj; simp at hadj) | (rw [h13] at hadj; simp at hadj) |
                (rw [h23] at hadj; simp at hadj) | (rw [h21] at hadj; simp at hadj) | (rw [h31] at hadj; simp at hadj) |
                (rw [h32] at hadj; simp at hadj)
          · rw [if_pos hu0, if_neg hv0]; split_ifs <;> omega
          · rw [if_neg hu0, if_pos hv0]; split_ifs <;> omega
          · by_cases huy : u = y <;> by_cases hvy : v = y
            · exact absurd (huy.trans hvy.symm) huv
            · rw [if_neg hu0, if_neg hv0, if_pos huy, if_neg hvy]; omega
            · rw [if_neg hu0, if_neg hv0, if_neg huy, if_pos hvy]; omega
            · have huz : u = z := by rcases hall u hu with h | h | h | h | h <;> first | exact h | exact absurd h huy | exact absurd (Or.inl h) hu0 | exact absurd (Or.inr (Or.inl h)) hu0 | exact absurd (Or.inr (Or.inr h)) hu0
              have hvz : v = z := by rcases hall v hv with h | h | h | h | h <;> first | exact h | exact absurd h hvy | exact absurd (Or.inl h) hv0 | exact absurd (Or.inr (Or.inl h)) hv0 | exact absurd (Or.inr (Or.inr h)) hv0
              exact absurd (huz.trans hvz.symm) huv
      -- Now split on whether {c, d, e} has a non-edge!
      by_cases hcd_f : adj m c d = false
      · exact hcol_2pairs a b c d e ha hb hc hd he hab_f hcd_f hall5
          hca.symm hda.symm hea.symm hcb.symm hdb.symm heb.symm hce hde
      · by_cases hce_f : adj m c e = false
        · exact hcol_2pairs a b c e d ha hb hc he hd hab_f hce_f
            (fun u hu => by rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;> simp)
            hca.symm hea.symm hda.symm hcb.symm heb.symm hdb.symm hcd hde.symm
        · by_cases hde_f : adj m d e = false
          · exact hcol_2pairs a b d e c ha hb hd he hc hab_f hde_f
              (fun u hu => by rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;> simp)
              hda.symm hea.symm hca.symm hdb.symm heb.symm hcb.symm hcd.symm hce.symm
          · -- {c, d, e} is a triangle! Since V \ {b} is not K4, a misses one of {c, d, e}!
            have hcd_t : adj m c d = true := by cases h : adj m c d <;> simp_all
            have hce_t : adj m c e = true := by cases h : adj m c e <;> simp_all
            have hde_t : adj m d e = true := by cases h : adj m d e <;> simp_all
            have ha_miss : adj m a c = false ∨ adj m a d = false ∨ adj m a e = false := by
              obtain ⟨u, hu, v, hv, hub, hvb, huv, hna⟩ := hno b hb
              rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;>
              rcases hall5 v hv with rfl | rfl | rfl | rfl | rfl
              all_goals first
                | exact absurd rfl huv
                | exact absurd rfl hub
                | exact absurd rfl hvb
                | exact Or.inl hna
                | exact Or.inr (Or.inl hna)
                | exact Or.inr (Or.inr hna)
                | exact Or.inl (by rwa [adj_symm] at hna)
                | exact Or.inr (Or.inl (by rwa [adj_symm] at hna))
                | exact Or.inr (Or.inr (by rwa [adj_symm] at hna))
                | (rw [hcd_t] at hna; exact absurd hna (by decide))
                | (rw [hce_t] at hna; exact absurd hna (by decide))
                | (rw [hde_t] at hna; exact absurd hna (by decide))
                | (rw [adj_symm, hcd_t] at hna; exact absurd hna (by decide))
                | (rw [adj_symm, hce_t] at hna; exact absurd hna (by decide))
                | (rw [adj_symm, hde_t] at hna; exact absurd hna (by decide))
            have hb_miss : adj m b c = false ∨ adj m b d = false ∨ adj m b e = false := by
              obtain ⟨u, hu, v, hv, hua, hva, huv, hna⟩ := hno a ha
              rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;>
              rcases hall5 v hv with rfl | rfl | rfl | rfl | rfl
              all_goals first
                | exact absurd rfl huv
                | exact absurd rfl hua
                | exact absurd rfl hva
                | exact Or.inl hna
                | exact Or.inr (Or.inl hna)
                | exact Or.inr (Or.inr hna)
                | exact Or.inl (by rwa [adj_symm] at hna)
                | exact Or.inr (Or.inl (by rwa [adj_symm] at hna))
                | exact Or.inr (Or.inr (by rwa [adj_symm] at hna))
                | (rw [hcd_t] at hna; exact absurd hna (by decide))
                | (rw [hce_t] at hna; exact absurd hna (by decide))
                | (rw [hde_t] at hna; exact absurd hna (by decide))
                | (rw [adj_symm, hcd_t] at hna; exact absurd hna (by decide))
                | (rw [adj_symm, hce_t] at hna; exact absurd hna (by decide))
                | (rw [adj_symm, hde_t] at hna; exact absurd hna (by decide))
            rcases ha_miss with hac_f | had_f | hae_f <;>
            rcases hb_miss with hbc_f | hbd_f | hbe_f
            · exact hcol_ind3 a b c d e hab_f hac_f hbc_f hall5
                hda.symm hea.symm hdb.symm heb.symm hcd hce hde
            · exact hcol_2pairs a c b d e ha hc hb hd he hac_f hbd_f
                (fun u hu => by rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;> simp)
                hab_ne hda.symm hea.symm hcb hcd hce heb.symm hde
            · exact hcol_2pairs a c b e d ha hc hb he hd hac_f hbe_f
                (fun u hu => by rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;> simp)
                hab_ne hea.symm hda.symm hcb hce hcd hdb.symm hde.symm
            · exact hcol_2pairs a d b c e ha hd hb hc he had_f hbc_f
                (fun u hu => by rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;> simp)
                hab_ne hca.symm hea.symm hdb hcd.symm hde heb.symm hce
            · exact hcol_ind3 a b d c e hab_f had_f hbd_f
                (fun u hu => by rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;> simp)
                hca.symm hea.symm hcb.symm heb.symm hcd.symm hde hce
            · exact hcol_2pairs a d b e c ha hd hb he hc had_f hbe_f
                (fun u hu => by rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;> simp)
                hab_ne hea.symm hca.symm hdb hde hcd.symm hcb.symm hce.symm
            · exact hcol_2pairs a e b c d ha he hb hc hd hae_f hbc_f
                (fun u hu => by rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;> simp)
                hab_ne hca.symm hda.symm heb hce.symm hde.symm hdb.symm hcd
            · exact hcol_2pairs a e b d c ha he hb hd hc hae_f hbd_f
                (fun u hu => by rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;> simp)
                hab_ne hda.symm hca.symm heb hde.symm hce.symm hcb.symm hcd.symm
            · exact hcol_ind3 a b e c d hab_f hae_f hbe_f
                (fun u hu => by rcases hall5 u hu with rfl | rfl | rfl | rfl | rfl <;> simp)
                hca.symm hda.symm hcb.symm hdb.symm hce.symm hde.symm hcd

theorem main_proof :
    ∃ rules : List PEqualNP.UniformTemplate.Rule,
      rules.length ≤ 38 ∧
      PEqualNP.UniformTemplate.WellFormed 2 true rules = true ∧
      PEqualNP.UniformTemplate.rightTo 5 2 rules = true := by
  refine ⟨myRules, by decide, by decide, ?_⟩
  unfold rightTo
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro k hk m _
  rw [answer_eq_noK4 (k + 1) m (by omega) (by omega), threeCol_eq_noK4 (k + 1) m (by omega) (by omega)]

end PEqualNP.Outside.L_meta_115957

theorem PEqualNP.Outside.L_meta_115957 :
  ∃ rules : List PEqualNP.UniformTemplate.Rule, rules.length ≤ 38 ∧ PEqualNP.UniformTemplate.WellFormed 2 true rules = true ∧ PEqualNP.UniformTemplate.rightTo 5 2 rules = true :=
  PEqualNP.Outside.L_meta_115957.main_proof

