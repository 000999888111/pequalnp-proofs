import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_7484

open PEqualNP.UniformTemplate

set_option maxRecDepth 100000 in
def T : List Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 143, PEqualNP.UniformTemplate.Rule.prev 153, PEqualNP.UniformTemplate.Rule.prev 161, PEqualNP.UniformTemplate.Rule.prev 162, PEqualNP.UniformTemplate.Rule.prev 164, PEqualNP.UniformTemplate.Rule.prev 165, PEqualNP.UniformTemplate.Rule.prev 166, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 1 3, PEqualNP.UniformTemplate.Rule.or 2 3, PEqualNP.UniformTemplate.Rule.or 11 3, PEqualNP.UniformTemplate.Rule.not 14, PEqualNP.UniformTemplate.Rule.and 8 1, PEqualNP.UniformTemplate.Rule.ex 1 16, PEqualNP.UniformTemplate.Rule.and 10 17, PEqualNP.UniformTemplate.Rule.ex 2 18, PEqualNP.UniformTemplate.Rule.and 8 2, PEqualNP.UniformTemplate.Rule.ex 1 20, PEqualNP.UniformTemplate.Rule.and 10 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.and 8 3, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 10 25, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.and 19 23, PEqualNP.UniformTemplate.Rule.and 19 27, PEqualNP.UniformTemplate.Rule.and 23 27, PEqualNP.UniformTemplate.Rule.and 28 27, PEqualNP.UniformTemplate.Rule.and 15 31, PEqualNP.UniformTemplate.Rule.or 28 29, PEqualNP.UniformTemplate.Rule.or 33 30, PEqualNP.UniformTemplate.Rule.and 15 34, PEqualNP.UniformTemplate.Rule.or 19 23, PEqualNP.UniformTemplate.Rule.or 36 27, PEqualNP.UniformTemplate.Rule.and 15 37, PEqualNP.UniformTemplate.Rule.ex 1 32, PEqualNP.UniformTemplate.Rule.ex 1 35, PEqualNP.UniformTemplate.Rule.ex 1 38, PEqualNP.UniformTemplate.Rule.not 39, PEqualNP.UniformTemplate.Rule.and 42 35, PEqualNP.UniformTemplate.Rule.or 32 43, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 45 38, PEqualNP.UniformTemplate.Rule.not 41, PEqualNP.UniformTemplate.Rule.and 47 15, PEqualNP.UniformTemplate.Rule.or 46 48, PEqualNP.UniformTemplate.Rule.or 44 49, PEqualNP.UniformTemplate.Rule.and 8 50, PEqualNP.UniformTemplate.Rule.ex 1 51, PEqualNP.UniformTemplate.Rule.and 52 9, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.not 54, PEqualNP.UniformTemplate.Rule.and 50 56, PEqualNP.UniformTemplate.Rule.and 55 57, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.and 58 59, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 19 61, PEqualNP.UniformTemplate.Rule.and 58 62, PEqualNP.UniformTemplate.Rule.not 27, PEqualNP.UniformTemplate.Rule.and 28 64, PEqualNP.UniformTemplate.Rule.and 58 65, PEqualNP.UniformTemplate.Rule.and 58 31, PEqualNP.UniformTemplate.Rule.ex 1 67, PEqualNP.UniformTemplate.Rule.and 8 67, PEqualNP.UniformTemplate.Rule.ex 1 69, PEqualNP.UniformTemplate.Rule.and 10 70, PEqualNP.UniformTemplate.Rule.ex 2 71, PEqualNP.UniformTemplate.Rule.and 72 1, PEqualNP.UniformTemplate.Rule.and 72 2, PEqualNP.UniformTemplate.Rule.and 72 3, PEqualNP.UniformTemplate.Rule.or 5 73, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 77, PEqualNP.UniformTemplate.Rule.and 10 78, PEqualNP.UniformTemplate.Rule.ex 2 79, PEqualNP.UniformTemplate.Rule.and 11 80, PEqualNP.UniformTemplate.Rule.or 76 81, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 82 83, PEqualNP.UniformTemplate.Rule.ex 1 84, PEqualNP.UniformTemplate.Rule.or 6 73, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 87, PEqualNP.UniformTemplate.Rule.and 10 88, PEqualNP.UniformTemplate.Rule.ex 2 89, PEqualNP.UniformTemplate.Rule.and 12 90, PEqualNP.UniformTemplate.Rule.or 86 91, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.and 92 93, PEqualNP.UniformTemplate.Rule.ex 1 94, PEqualNP.UniformTemplate.Rule.or 7 74, PEqualNP.UniformTemplate.Rule.and 8 7, PEqualNP.UniformTemplate.Rule.ex 1 97, PEqualNP.UniformTemplate.Rule.and 10 98, PEqualNP.UniformTemplate.Rule.ex 2 99, PEqualNP.UniformTemplate.Rule.and 13 100, PEqualNP.UniformTemplate.Rule.or 96 101, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.and 102 103, PEqualNP.UniformTemplate.Rule.ex 1 104, PEqualNP.UniformTemplate.Rule.or 85 95, PEqualNP.UniformTemplate.Rule.or 106 105, PEqualNP.UniformTemplate.Rule.not 107, PEqualNP.UniformTemplate.Rule.and 68 108, PEqualNP.UniformTemplate.Rule.and 5 74, PEqualNP.UniformTemplate.Rule.ex 1 110, PEqualNP.UniformTemplate.Rule.not 111, PEqualNP.UniformTemplate.Rule.and 109 112, PEqualNP.UniformTemplate.Rule.not 113, PEqualNP.UniformTemplate.Rule.and 109 114, PEqualNP.UniformTemplate.Rule.and 6 75, PEqualNP.UniformTemplate.Rule.ex 1 116, PEqualNP.UniformTemplate.Rule.not 117, PEqualNP.UniformTemplate.Rule.and 115 118, PEqualNP.UniformTemplate.Rule.not 119, PEqualNP.UniformTemplate.Rule.and 114 120, PEqualNP.UniformTemplate.Rule.and 109 121, PEqualNP.UniformTemplate.Rule.and 7 75, PEqualNP.UniformTemplate.Rule.ex 1 123, PEqualNP.UniformTemplate.Rule.not 124, PEqualNP.UniformTemplate.Rule.and 122 125, PEqualNP.UniformTemplate.Rule.not 126, PEqualNP.UniformTemplate.Rule.and 121 127, PEqualNP.UniformTemplate.Rule.and 109 128, PEqualNP.UniformTemplate.Rule.and 113 5, PEqualNP.UniformTemplate.Rule.and 119 6, PEqualNP.UniformTemplate.Rule.and 126 7, PEqualNP.UniformTemplate.Rule.or 130 131, PEqualNP.UniformTemplate.Rule.not 133, PEqualNP.UniformTemplate.Rule.and 1 134, PEqualNP.UniformTemplate.Rule.and 2 130, PEqualNP.UniformTemplate.Rule.or 135 136, PEqualNP.UniformTemplate.Rule.and 3 131, PEqualNP.UniformTemplate.Rule.or 137 138, PEqualNP.UniformTemplate.Rule.or 113 119, PEqualNP.UniformTemplate.Rule.and 140 67, PEqualNP.UniformTemplate.Rule.or 60 141, PEqualNP.UniformTemplate.Rule.or 139 142, PEqualNP.UniformTemplate.Rule.or 130 132, PEqualNP.UniformTemplate.Rule.not 144, PEqualNP.UniformTemplate.Rule.and 2 145, PEqualNP.UniformTemplate.Rule.and 1 130, PEqualNP.UniformTemplate.Rule.or 146 147, PEqualNP.UniformTemplate.Rule.and 3 132, PEqualNP.UniformTemplate.Rule.or 148 149, PEqualNP.UniformTemplate.Rule.and 126 67, PEqualNP.UniformTemplate.Rule.or 63 151, PEqualNP.UniformTemplate.Rule.or 150 152, PEqualNP.UniformTemplate.Rule.or 131 132, PEqualNP.UniformTemplate.Rule.not 154, PEqualNP.UniformTemplate.Rule.and 3 155, PEqualNP.UniformTemplate.Rule.and 1 131, PEqualNP.UniformTemplate.Rule.or 156 157, PEqualNP.UniformTemplate.Rule.and 2 132, PEqualNP.UniformTemplate.Rule.or 158 159, PEqualNP.UniformTemplate.Rule.or 160 66, PEqualNP.UniformTemplate.Rule.or 4 129, PEqualNP.UniformTemplate.Rule.and 68 107, PEqualNP.UniformTemplate.Rule.and 163 82, PEqualNP.UniformTemplate.Rule.and 163 92, PEqualNP.UniformTemplate.Rule.and 163 102, PEqualNP.UniformTemplate.Rule.not 162, PEqualNP.UniformTemplate.Rule.or 143 153, PEqualNP.UniformTemplate.Rule.or 168 161, PEqualNP.UniformTemplate.Rule.and 167 169]

set_option maxRecDepth 100000 in
theorem T_length : T.length = 170 := rfl

theorem testBit_maskOf_aux (l : List ℕ) (p : ℕ → Bool) (acc : ℕ) (t : ℕ) :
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

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [testBit_maskOf_aux]
  simp [List.mem_range]

def stepF (n r m : ℕ) (prv : List ℕ) (cur : List ℕ) (rl : Rule) : List ℕ :=
  cur ++ [evalRule n r m prv cur rl]

theorem foldl_ex (n r m : ℕ) (prv : List ℕ) :
    ∀ (rules : List Rule) (acc : List ℕ), ∃ l, rules.foldl (stepF n r m prv) acc = acc ++ l
  | [], acc => ⟨[], by simp⟩
  | rl :: rs, acc => by
    obtain ⟨l, hl⟩ := foldl_ex n r m prv rs (acc ++ [evalRule n r m prv acc rl])
    exact ⟨evalRule n r m prv acc rl :: l, by simp only [List.foldl_cons, stepF]; rw [hl]; simp⟩

theorem foldl_get (n r m : ℕ) (prv : List ℕ) :
    ∀ (rules : List Rule) (acc : List ℕ) (j : ℕ), j < rules.length →
    (rules.foldl (stepF n r m prv) acc).getD (acc.length + j) 0 =
      evalRule n r m prv ((rules.foldl (stepF n r m prv) acc).take (acc.length + j))
        (rules.getD j (.eq 1 1))
  | [], acc, j, h => by simp at h
  | rl :: rs, acc, 0, _ => by
    obtain ⟨l, hl⟩ := foldl_ex n r m prv rs (acc ++ [evalRule n r m prv acc rl])
    simp only [List.foldl_cons, stepF]
    rw [hl]
    simp
  | rl :: rs, acc, j+1, h => by
    have := foldl_get n r m prv rs (acc ++ [evalRule n r m prv acc rl]) j
      (by simp at h; omega)
    simp only [List.foldl_cons]
    have e : acc.length + (j+1) = (acc ++ [evalRule n r m prv acc rl]).length + j := by
      simp; omega
    rw [e]
    exact this

theorem round_get (n r m : ℕ) (prv : List ℕ) (rules : List Rule) (j : ℕ) (hj : j < rules.length) :
    getRel (round n r m rules prv) (j+1) =
      evalRule n r m prv ((round n r m rules prv).take j) (rules.getD j (.eq 1 1)) := by
  have := foldl_get n r m prv rules [] j hj
  simp only [List.length_nil, Nat.zero_add] at this
  exact this

theorem getRel_take (l : List ℕ) (k i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ k) :
    getRel (l.take k) i = getRel l i := by
  unfold getRel
  have : i - 1 < k := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, this]

def R (n m : ℕ) (prv : List ℕ) : List ℕ := round n 2 m T prv

theorem R_rule {n m : ℕ} {prv : List ℕ} {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 170) :
    getRel (R n m prv) j =
      evalRule n 2 m prv ((R n m prv).take (j-1)) (T.getD (j-1) (.eq 1 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact round_get n 2 m prv T j (by rw [T_length]; omega)

theorem tup_lt {n u w : ℕ} (hu : u < n) (hw : w < n) : u + n * w < n ^ 2 := by
  have : n * w + n ≤ n * n := by
    have := Nat.mul_le_mul_left n (show w + 1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  rw [sq]; omega

theorem dig1 {n u w : ℕ} (hu : u < n) : dig n (u + n * w) 1 = u := by
  simp [dig, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

theorem dig2 {n u w : ℕ} (hu : u < n) (hw : w < n) : dig n (u + n * w) 2 = w := by
  have hn : 0 < n := by omega
  simp only [dig, show 2 - 1 = 1 from rfl, pow_one]
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hu, zero_add, Nat.mod_eq_of_lt hw]

theorem setDig1 {n u w v : ℕ} (hu : u < n) : setDig n (u + n * w) 1 v = v + n * w := by
  unfold setDig
  rw [dig1 hu]
  simp only [Nat.sub_self, pow_zero, mul_one]
  omega

theorem setDig2 {n u w v : ℕ} (hu : u < n) (hw : w < n) : setDig n (u + n * w) 2 v = u + n * v := by
  unfold setDig
  rw [dig2 hu hw]
  simp only [show 2 - 1 = 1 from rfl, pow_one, mul_comm w n, mul_comm v n]
  omega

theorem any_congr' {n : ℕ} {p q : ℕ → Bool} (h : ∀ v < n, p v = q v) :
    (List.range n).any p = (List.range n).any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h'⟩; exact ⟨v, hv, (h v hv) ▸ h'⟩
  · rintro ⟨v, hv, h'⟩; exact ⟨v, hv, (h v hv).symm ▸ h'⟩

section kinds
variable {n m : ℕ} {prv : List ℕ}

theorem bit_prev {j i : ℕ} (hj : 1 ≤ j ∧ j ≤ 170) (hr : T.getD (j-1) (.eq 1 1) = .prev i) (t : ℕ) :
    (getRel (R n m prv) j).testBit t = (getRel prv i).testBit t := by
  rw [R_rule hj, hr]; rfl

theorem bit_eq12 {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 170) (hr : T.getD (j-1) (.eq 1 1) = .eq 1 2)
    {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) j).testBit (u + n * w) = (u == w) := by
  rw [R_rule hj, hr]; simp only [evalRule]
  rw [testBit_maskOf, dig1 hu, dig2 hu hw, decide_eq_true (tup_lt hu hw), Bool.true_and]

theorem bit_lt21 {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 170) (hr : T.getD (j-1) (.eq 1 1) = .lt 2 1)
    {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) j).testBit (u + n * w) = decide (w < u) := by
  rw [R_rule hj, hr]; simp only [evalRule]
  rw [testBit_maskOf, dig1 hu, dig2 hu hw, decide_eq_true (tup_lt hu hw), Bool.true_and]

theorem bit_E12 {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 170) (hr : T.getD (j-1) (.eq 1 1) = .E 1 2)
    {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) j).testBit (u + n * w) = adj m u w := by
  rw [R_rule hj, hr]; simp only [evalRule]
  rw [testBit_maskOf, dig1 hu, dig2 hu hw, decide_eq_true (tup_lt hu hw), Bool.true_and]

theorem bit_and {j i k : ℕ} (hj : 1 ≤ j ∧ j ≤ 170) (hr : T.getD (j-1) (.eq 1 1) = .and i k)
    (hi : 1 ≤ i ∧ i < j) (hk : 1 ≤ k ∧ k < j) (t : ℕ) :
    (getRel (R n m prv) j).testBit t =
      ((getRel (R n m prv) i).testBit t && (getRel (R n m prv) k).testBit t) := by
  rw [R_rule hj, hr]; simp only [evalRule]
  rw [Nat.testBit_and, getRel_take _ _ _ hi.1 (by omega), getRel_take _ _ _ hk.1 (by omega)]

theorem bit_or {j i k : ℕ} (hj : 1 ≤ j ∧ j ≤ 170) (hr : T.getD (j-1) (.eq 1 1) = .or i k)
    (hi : 1 ≤ i ∧ i < j) (hk : 1 ≤ k ∧ k < j) (t : ℕ) :
    (getRel (R n m prv) j).testBit t =
      ((getRel (R n m prv) i).testBit t || (getRel (R n m prv) k).testBit t) := by
  rw [R_rule hj, hr]; simp only [evalRule]
  rw [Nat.testBit_or, getRel_take _ _ _ hi.1 (by omega), getRel_take _ _ _ hk.1 (by omega)]

theorem bit_not {j i : ℕ} (hj : 1 ≤ j ∧ j ≤ 170) (hr : T.getD (j-1) (.eq 1 1) = .not i)
    (hi : 1 ≤ i ∧ i < j) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) j).testBit (u + n * w) = !(getRel (R n m prv) i).testBit (u + n * w) := by
  rw [R_rule hj, hr]; simp only [evalRule]
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, getRel_take _ _ _ hi.1 (by omega),
    decide_eq_true (tup_lt hu hw)]
  simp

theorem bit_ex1 {j i : ℕ} (hj : 1 ≤ j ∧ j ≤ 170) (hr : T.getD (j-1) (.eq 1 1) = .ex 1 i)
    (hi : 1 ≤ i ∧ i < j) {u w : ℕ} (hu : u < n) (hw : w < n) (q : ℕ → Bool)
    (hq : ∀ v < n, (getRel (R n m prv) i).testBit (v + n * w) = q v) :
    (getRel (R n m prv) j).testBit (u + n * w) = (List.range n).any q := by
  rw [R_rule hj, hr]; simp only [evalRule]
  rw [testBit_maskOf, decide_eq_true (tup_lt hu hw), Bool.true_and, getRel_take _ _ _ hi.1 (by omega)]
  exact any_congr' (fun v hv => by rw [setDig1 hu]; exact hq v hv)

theorem bit_ex2 {j i : ℕ} (hj : 1 ≤ j ∧ j ≤ 170) (hr : T.getD (j-1) (.eq 1 1) = .ex 2 i)
    (hi : 1 ≤ i ∧ i < j) {u w : ℕ} (hu : u < n) (hw : w < n) (q : ℕ → Bool)
    (hq : ∀ v < n, (getRel (R n m prv) i).testBit (u + n * v) = q v) :
    (getRel (R n m prv) j).testBit (u + n * w) = (List.range n).any q := by
  rw [R_rule hj, hr]; simp only [evalRule]
  rw [testBit_maskOf, decide_eq_true (tup_lt hu hw), Bool.true_and, getRel_take _ _ _ hi.1 (by omega)]
  exact any_congr' (fun v hv => by rw [setDig2 hu hw]; exact hq v hv)

end kinds

structure Inv (n m : ℕ) (s : List ℕ) : Prop where
  a143 : ∀ u w, u < n → w < n → (getRel s 143).testBit (u + n * w) = (getRel s 143).testBit u
  a153 : ∀ u w, u < n → w < n → (getRel s 153).testBit (u + n * w) = (getRel s 153).testBit u
  a161 : ∀ u w, u < n → w < n → (getRel s 161).testBit (u + n * w) = (getRel s 161).testBit u
  a164 : ∀ u w, u < n → w < n → (getRel s 164).testBit (u + n * w) = (getRel s 164).testBit u
  a165 : ∀ u w, u < n → w < n → (getRel s 165).testBit (u + n * w) = (getRel s 165).testBit u
  a166 : ∀ u w, u < n → w < n → (getRel s 166).testBit (u + n * w) = (getRel s 166).testBit u
  a162 : ∀ u w, u < n → w < n → (getRel s 162).testBit (u + n * w) = (getRel s 162).testBit 0
  b143 : ∀ u v, u < n → v < n → adj m u v = true →
    ¬ ((getRel s 143).testBit u = true ∧ (getRel s 143).testBit v = true)
  b153 : ∀ u v, u < n → v < n → adj m u v = true →
    ¬ ((getRel s 153).testBit u = true ∧ (getRel s 153).testBit v = true)
  b161 : ∀ u v, u < n → v < n → adj m u v = true →
    ¬ ((getRel s 161).testBit u = true ∧ (getRel s 161).testBit v = true)
  acc : ∀ u, u < n → (getRel s 170).testBit u = true →
    ((getRel s 143).testBit u || (getRel s 153).testBit u || (getRel s 161).testBit u) = true

def S1 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (getRel prv 143).testBit u

def S2 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (getRel prv 153).testBit u

def S3 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (getRel prv 161).testBit u

def S4 (n m : ℕ) (prv : List ℕ) : Bool :=
  (getRel prv 162).testBit 0

def S5 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (getRel prv 164).testBit u

def S6 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (getRel prv 165).testBit u

def S7 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (getRel prv 166).testBit u

def S8 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (u == w)

def S9 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  decide (w < u)

def S10 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  adj m u w

def S11 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S1 n m prv u) || (S2 n m prv u)

def S12 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S1 n m prv u) || (S3 n m prv u)

def S13 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S2 n m prv u) || (S3 n m prv u)

def S14 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S11 n m prv u) || (S3 n m prv u)

def S15 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  !(S14 n m prv u)

def S16 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S8 n m prv u w) && (S1 n m prv u)

def S17 (n m : ℕ) (prv : List ℕ) (w : ℕ) : Bool :=
  (List.range n).any fun v => (S16 n m prv v w)

def S18 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S10 n m prv u w) && (S17 n m prv w)

def S19 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (List.range n).any fun v => (S18 n m prv u v)

def S20 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S8 n m prv u w) && (S2 n m prv u)

def S21 (n m : ℕ) (prv : List ℕ) (w : ℕ) : Bool :=
  (List.range n).any fun v => (S20 n m prv v w)

def S22 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S10 n m prv u w) && (S21 n m prv w)

def S23 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (List.range n).any fun v => (S22 n m prv u v)

def S24 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S8 n m prv u w) && (S3 n m prv u)

def S25 (n m : ℕ) (prv : List ℕ) (w : ℕ) : Bool :=
  (List.range n).any fun v => (S24 n m prv v w)

def S26 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S10 n m prv u w) && (S25 n m prv w)

def S27 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (List.range n).any fun v => (S26 n m prv u v)

def S28 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S19 n m prv u) && (S23 n m prv u)

def S29 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S19 n m prv u) && (S27 n m prv u)

def S30 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S23 n m prv u) && (S27 n m prv u)

def S31 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S28 n m prv u) && (S27 n m prv u)

def S32 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S15 n m prv u) && (S31 n m prv u)

def S33 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S28 n m prv u) || (S29 n m prv u)

def S34 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S33 n m prv u) || (S30 n m prv u)

def S35 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S15 n m prv u) && (S34 n m prv u)

def S36 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S19 n m prv u) || (S23 n m prv u)

def S37 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S36 n m prv u) || (S27 n m prv u)

def S38 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S15 n m prv u) && (S37 n m prv u)

def S39 (n m : ℕ) (prv : List ℕ) : Bool :=
  (List.range n).any fun v => (S32 n m prv v)

def S40 (n m : ℕ) (prv : List ℕ) : Bool :=
  (List.range n).any fun v => (S35 n m prv v)

def S41 (n m : ℕ) (prv : List ℕ) : Bool :=
  (List.range n).any fun v => (S38 n m prv v)

def S42 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S39 n m prv)

def S43 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S42 n m prv) && (S35 n m prv u)

def S44 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S32 n m prv u) || (S43 n m prv u)

def S45 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S40 n m prv)

def S46 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S45 n m prv) && (S38 n m prv u)

def S47 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S41 n m prv)

def S48 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S47 n m prv) && (S15 n m prv u)

def S49 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S46 n m prv u) || (S48 n m prv u)

def S50 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S44 n m prv u) || (S49 n m prv u)

def S51 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S8 n m prv u w) && (S50 n m prv u)

def S52 (n m : ℕ) (prv : List ℕ) (w : ℕ) : Bool :=
  (List.range n).any fun v => (S51 n m prv v w)

def S53 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S52 n m prv w) && (S9 n m prv u w)

def S54 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (List.range n).any fun v => (S53 n m prv u v)

def S55 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S4 n m prv)

def S56 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  !(S54 n m prv u)

def S57 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S50 n m prv u) && (S56 n m prv u)

def S58 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S55 n m prv) && (S57 n m prv u)

def S59 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  !(S19 n m prv u)

def S60 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S58 n m prv u) && (S59 n m prv u)

def S61 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  !(S23 n m prv u)

def S62 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S19 n m prv u) && (S61 n m prv u)

def S63 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S58 n m prv u) && (S62 n m prv u)

def S64 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  !(S27 n m prv u)

def S65 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S28 n m prv u) && (S64 n m prv u)

def S66 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S58 n m prv u) && (S65 n m prv u)

def S67 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S58 n m prv u) && (S31 n m prv u)

def S68 (n m : ℕ) (prv : List ℕ) : Bool :=
  (List.range n).any fun v => (S67 n m prv v)

def S69 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S8 n m prv u w) && (S67 n m prv u)

def S70 (n m : ℕ) (prv : List ℕ) (w : ℕ) : Bool :=
  (List.range n).any fun v => (S69 n m prv v w)

def S71 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S10 n m prv u w) && (S70 n m prv w)

def S72 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (List.range n).any fun v => (S71 n m prv u v)

def S73 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S72 n m prv u) && (S1 n m prv u)

def S74 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S72 n m prv u) && (S2 n m prv u)

def S75 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S72 n m prv u) && (S3 n m prv u)

def S76 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S5 n m prv u) || (S73 n m prv u)

def S77 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S8 n m prv u w) && (S5 n m prv u)

def S78 (n m : ℕ) (prv : List ℕ) (w : ℕ) : Bool :=
  (List.range n).any fun v => (S77 n m prv v w)

def S79 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S10 n m prv u w) && (S78 n m prv w)

def S80 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (List.range n).any fun v => (S79 n m prv u v)

def S81 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S11 n m prv u) && (S80 n m prv u)

def S82 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S76 n m prv u) || (S81 n m prv u)

def S83 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  !(S5 n m prv u)

def S84 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S82 n m prv u) && (S83 n m prv u)

def S85 (n m : ℕ) (prv : List ℕ) : Bool :=
  (List.range n).any fun v => (S84 n m prv v)

def S86 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S6 n m prv u) || (S73 n m prv u)

def S87 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S8 n m prv u w) && (S6 n m prv u)

def S88 (n m : ℕ) (prv : List ℕ) (w : ℕ) : Bool :=
  (List.range n).any fun v => (S87 n m prv v w)

def S89 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S10 n m prv u w) && (S88 n m prv w)

def S90 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (List.range n).any fun v => (S89 n m prv u v)

def S91 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S12 n m prv u) && (S90 n m prv u)

def S92 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S86 n m prv u) || (S91 n m prv u)

def S93 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  !(S6 n m prv u)

def S94 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S92 n m prv u) && (S93 n m prv u)

def S95 (n m : ℕ) (prv : List ℕ) : Bool :=
  (List.range n).any fun v => (S94 n m prv v)

def S96 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S7 n m prv u) || (S74 n m prv u)

def S97 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S8 n m prv u w) && (S7 n m prv u)

def S98 (n m : ℕ) (prv : List ℕ) (w : ℕ) : Bool :=
  (List.range n).any fun v => (S97 n m prv v w)

def S99 (n m : ℕ) (prv : List ℕ) (u : ℕ) (w : ℕ) : Bool :=
  (S10 n m prv u w) && (S98 n m prv w)

def S100 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (List.range n).any fun v => (S99 n m prv u v)

def S101 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S13 n m prv u) && (S100 n m prv u)

def S102 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S96 n m prv u) || (S101 n m prv u)

def S103 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  !(S7 n m prv u)

def S104 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S102 n m prv u) && (S103 n m prv u)

def S105 (n m : ℕ) (prv : List ℕ) : Bool :=
  (List.range n).any fun v => (S104 n m prv v)

def S106 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S85 n m prv) || (S95 n m prv)

def S107 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S106 n m prv) || (S105 n m prv)

def S108 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S107 n m prv)

def S109 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S68 n m prv) && (S108 n m prv)

def S110 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S5 n m prv u) && (S74 n m prv u)

def S111 (n m : ℕ) (prv : List ℕ) : Bool :=
  (List.range n).any fun v => (S110 n m prv v)

def S112 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S111 n m prv)

def S113 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S109 n m prv) && (S112 n m prv)

def S114 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S113 n m prv)

def S115 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S109 n m prv) && (S114 n m prv)

def S116 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S6 n m prv u) && (S75 n m prv u)

def S117 (n m : ℕ) (prv : List ℕ) : Bool :=
  (List.range n).any fun v => (S116 n m prv v)

def S118 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S117 n m prv)

def S119 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S115 n m prv) && (S118 n m prv)

def S120 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S119 n m prv)

def S121 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S114 n m prv) && (S120 n m prv)

def S122 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S109 n m prv) && (S121 n m prv)

def S123 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S7 n m prv u) && (S75 n m prv u)

def S124 (n m : ℕ) (prv : List ℕ) : Bool :=
  (List.range n).any fun v => (S123 n m prv v)

def S125 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S124 n m prv)

def S126 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S122 n m prv) && (S125 n m prv)

def S127 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S126 n m prv)

def S128 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S121 n m prv) && (S127 n m prv)

def S129 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S109 n m prv) && (S128 n m prv)

def S130 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S113 n m prv) && (S5 n m prv u)

def S131 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S119 n m prv) && (S6 n m prv u)

def S132 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S126 n m prv) && (S7 n m prv u)

def S133 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S130 n m prv u) || (S131 n m prv u)

def S134 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  !(S133 n m prv u)

def S135 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S1 n m prv u) && (S134 n m prv u)

def S136 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S2 n m prv u) && (S130 n m prv u)

def S137 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S135 n m prv u) || (S136 n m prv u)

def S138 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S3 n m prv u) && (S131 n m prv u)

def S139 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S137 n m prv u) || (S138 n m prv u)

def S140 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S113 n m prv) || (S119 n m prv)

def S141 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S140 n m prv) && (S67 n m prv u)

def S142 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S60 n m prv u) || (S141 n m prv u)

def S143 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S139 n m prv u) || (S142 n m prv u)

def S144 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S130 n m prv u) || (S132 n m prv u)

def S145 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  !(S144 n m prv u)

def S146 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S2 n m prv u) && (S145 n m prv u)

def S147 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S1 n m prv u) && (S130 n m prv u)

def S148 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S146 n m prv u) || (S147 n m prv u)

def S149 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S3 n m prv u) && (S132 n m prv u)

def S150 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S148 n m prv u) || (S149 n m prv u)

def S151 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S126 n m prv) && (S67 n m prv u)

def S152 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S63 n m prv u) || (S151 n m prv u)

def S153 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S150 n m prv u) || (S152 n m prv u)

def S154 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S131 n m prv u) || (S132 n m prv u)

def S155 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  !(S154 n m prv u)

def S156 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S3 n m prv u) && (S155 n m prv u)

def S157 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S1 n m prv u) && (S131 n m prv u)

def S158 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S156 n m prv u) || (S157 n m prv u)

def S159 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S2 n m prv u) && (S132 n m prv u)

def S160 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S158 n m prv u) || (S159 n m prv u)

def S161 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S160 n m prv u) || (S66 n m prv u)

def S162 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S4 n m prv) || (S129 n m prv)

def S163 (n m : ℕ) (prv : List ℕ) : Bool :=
  (S68 n m prv) && (S107 n m prv)

def S164 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S163 n m prv) && (S82 n m prv u)

def S165 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S163 n m prv) && (S92 n m prv u)

def S166 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S163 n m prv) && (S102 n m prv u)

def S167 (n m : ℕ) (prv : List ℕ) : Bool :=
  !(S162 n m prv)

def S168 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S143 n m prv u) || (S153 n m prv u)

def S169 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S168 n m prv u) || (S161 n m prv u)

def S170 (n m : ℕ) (prv : List ℕ) (u : ℕ) : Bool :=
  (S167 n m prv) && (S169 n m prv u)

section rules
variable {n m : ℕ} {prv : List ℕ}

theorem L1 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 1).testBit (u + n * w) = (S1 n m prv u) :=
  (bit_prev (j := 1) (by decide) rfl _).trans (hI.a143 u w hu hw)

theorem L2 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 2).testBit (u + n * w) = (S2 n m prv u) :=
  (bit_prev (j := 2) (by decide) rfl _).trans (hI.a153 u w hu hw)

theorem L3 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 3).testBit (u + n * w) = (S3 n m prv u) :=
  (bit_prev (j := 3) (by decide) rfl _).trans (hI.a161 u w hu hw)

theorem L4 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 4).testBit (u + n * w) = (S4 n m prv) :=
  (bit_prev (j := 4) (by decide) rfl _).trans (hI.a162 u w hu hw)

theorem L5 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 5).testBit (u + n * w) = (S5 n m prv u) :=
  (bit_prev (j := 5) (by decide) rfl _).trans (hI.a164 u w hu hw)

theorem L6 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 6).testBit (u + n * w) = (S6 n m prv u) :=
  (bit_prev (j := 6) (by decide) rfl _).trans (hI.a165 u w hu hw)

theorem L7 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 7).testBit (u + n * w) = (S7 n m prv u) :=
  (bit_prev (j := 7) (by decide) rfl _).trans (hI.a166 u w hu hw)

theorem L8 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 8).testBit (u + n * w) = (S8 n m prv u w) :=
  bit_eq12 (j := 8) (by decide) rfl hu hw

theorem L9 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 9).testBit (u + n * w) = (S9 n m prv u w) :=
  bit_lt21 (j := 9) (by decide) rfl hu hw

theorem L10 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 10).testBit (u + n * w) = (S10 n m prv u w) :=
  bit_E12 (j := 10) (by decide) rfl hu hw

theorem L11 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 11).testBit (u + n * w) = (S11 n m prv u) :=
  (bit_or (j := 11) (i := 1) (k := 2) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L1 hI hu hw) (L2 hI hu hw))

theorem L12 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 12).testBit (u + n * w) = (S12 n m prv u) :=
  (bit_or (j := 12) (i := 1) (k := 3) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L1 hI hu hw) (L3 hI hu hw))

theorem L13 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 13).testBit (u + n * w) = (S13 n m prv u) :=
  (bit_or (j := 13) (i := 2) (k := 3) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L2 hI hu hw) (L3 hI hu hw))

theorem L14 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 14).testBit (u + n * w) = (S14 n m prv u) :=
  (bit_or (j := 14) (i := 11) (k := 3) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L11 hI hu hw) (L3 hI hu hw))

theorem L15 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 15).testBit (u + n * w) = (S15 n m prv u) :=
  (bit_not (j := 15) (i := 14) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L14 hI hu hw))

theorem L16 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 16).testBit (u + n * w) = (S16 n m prv u w) :=
  (bit_and (j := 16) (i := 8) (k := 1) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L8 hI hu hw) (L1 hI hu hw))

theorem L17 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 17).testBit (u + n * w) = (S17 n m prv w) :=
  bit_ex1 (j := 17) (i := 16) (by decide) rfl (by decide) hu hw (fun v => (S16 n m prv v w)) (fun v hv => L16 hI hv hw)

theorem L18 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 18).testBit (u + n * w) = (S18 n m prv u w) :=
  (bit_and (j := 18) (i := 10) (k := 17) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L10 hI hu hw) (L17 hI hu hw))

theorem L19 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 19).testBit (u + n * w) = (S19 n m prv u) :=
  bit_ex2 (j := 19) (i := 18) (by decide) rfl (by decide) hu hw (fun v => (S18 n m prv u v)) (fun v hv => L18 hI hu hv)

theorem L20 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 20).testBit (u + n * w) = (S20 n m prv u w) :=
  (bit_and (j := 20) (i := 8) (k := 2) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L8 hI hu hw) (L2 hI hu hw))

theorem L21 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 21).testBit (u + n * w) = (S21 n m prv w) :=
  bit_ex1 (j := 21) (i := 20) (by decide) rfl (by decide) hu hw (fun v => (S20 n m prv v w)) (fun v hv => L20 hI hv hw)

theorem L22 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 22).testBit (u + n * w) = (S22 n m prv u w) :=
  (bit_and (j := 22) (i := 10) (k := 21) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L10 hI hu hw) (L21 hI hu hw))

theorem L23 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 23).testBit (u + n * w) = (S23 n m prv u) :=
  bit_ex2 (j := 23) (i := 22) (by decide) rfl (by decide) hu hw (fun v => (S22 n m prv u v)) (fun v hv => L22 hI hu hv)

theorem L24 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 24).testBit (u + n * w) = (S24 n m prv u w) :=
  (bit_and (j := 24) (i := 8) (k := 3) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L8 hI hu hw) (L3 hI hu hw))

theorem L25 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 25).testBit (u + n * w) = (S25 n m prv w) :=
  bit_ex1 (j := 25) (i := 24) (by decide) rfl (by decide) hu hw (fun v => (S24 n m prv v w)) (fun v hv => L24 hI hv hw)

theorem L26 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 26).testBit (u + n * w) = (S26 n m prv u w) :=
  (bit_and (j := 26) (i := 10) (k := 25) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L10 hI hu hw) (L25 hI hu hw))

theorem L27 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 27).testBit (u + n * w) = (S27 n m prv u) :=
  bit_ex2 (j := 27) (i := 26) (by decide) rfl (by decide) hu hw (fun v => (S26 n m prv u v)) (fun v hv => L26 hI hu hv)

theorem L28 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 28).testBit (u + n * w) = (S28 n m prv u) :=
  (bit_and (j := 28) (i := 19) (k := 23) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L19 hI hu hw) (L23 hI hu hw))

theorem L29 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 29).testBit (u + n * w) = (S29 n m prv u) :=
  (bit_and (j := 29) (i := 19) (k := 27) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L19 hI hu hw) (L27 hI hu hw))

theorem L30 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 30).testBit (u + n * w) = (S30 n m prv u) :=
  (bit_and (j := 30) (i := 23) (k := 27) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L23 hI hu hw) (L27 hI hu hw))

theorem L31 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 31).testBit (u + n * w) = (S31 n m prv u) :=
  (bit_and (j := 31) (i := 28) (k := 27) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L28 hI hu hw) (L27 hI hu hw))

theorem L32 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 32).testBit (u + n * w) = (S32 n m prv u) :=
  (bit_and (j := 32) (i := 15) (k := 31) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L15 hI hu hw) (L31 hI hu hw))

theorem L33 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 33).testBit (u + n * w) = (S33 n m prv u) :=
  (bit_or (j := 33) (i := 28) (k := 29) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L28 hI hu hw) (L29 hI hu hw))

theorem L34 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 34).testBit (u + n * w) = (S34 n m prv u) :=
  (bit_or (j := 34) (i := 33) (k := 30) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L33 hI hu hw) (L30 hI hu hw))

theorem L35 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 35).testBit (u + n * w) = (S35 n m prv u) :=
  (bit_and (j := 35) (i := 15) (k := 34) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L15 hI hu hw) (L34 hI hu hw))

theorem L36 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 36).testBit (u + n * w) = (S36 n m prv u) :=
  (bit_or (j := 36) (i := 19) (k := 23) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L19 hI hu hw) (L23 hI hu hw))

theorem L37 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 37).testBit (u + n * w) = (S37 n m prv u) :=
  (bit_or (j := 37) (i := 36) (k := 27) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L36 hI hu hw) (L27 hI hu hw))

theorem L38 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 38).testBit (u + n * w) = (S38 n m prv u) :=
  (bit_and (j := 38) (i := 15) (k := 37) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L15 hI hu hw) (L37 hI hu hw))

theorem L39 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 39).testBit (u + n * w) = (S39 n m prv) :=
  bit_ex1 (j := 39) (i := 32) (by decide) rfl (by decide) hu hw (fun v => (S32 n m prv v)) (fun v hv => L32 hI hv hw)

theorem L40 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 40).testBit (u + n * w) = (S40 n m prv) :=
  bit_ex1 (j := 40) (i := 35) (by decide) rfl (by decide) hu hw (fun v => (S35 n m prv v)) (fun v hv => L35 hI hv hw)

theorem L41 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 41).testBit (u + n * w) = (S41 n m prv) :=
  bit_ex1 (j := 41) (i := 38) (by decide) rfl (by decide) hu hw (fun v => (S38 n m prv v)) (fun v hv => L38 hI hv hw)

theorem L42 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 42).testBit (u + n * w) = (S42 n m prv) :=
  (bit_not (j := 42) (i := 39) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L39 hI hu hw))

theorem L43 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 43).testBit (u + n * w) = (S43 n m prv u) :=
  (bit_and (j := 43) (i := 42) (k := 35) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L42 hI hu hw) (L35 hI hu hw))

theorem L44 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 44).testBit (u + n * w) = (S44 n m prv u) :=
  (bit_or (j := 44) (i := 32) (k := 43) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L32 hI hu hw) (L43 hI hu hw))

theorem L45 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 45).testBit (u + n * w) = (S45 n m prv) :=
  (bit_not (j := 45) (i := 40) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L40 hI hu hw))

theorem L46 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 46).testBit (u + n * w) = (S46 n m prv u) :=
  (bit_and (j := 46) (i := 45) (k := 38) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L45 hI hu hw) (L38 hI hu hw))

theorem L47 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 47).testBit (u + n * w) = (S47 n m prv) :=
  (bit_not (j := 47) (i := 41) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L41 hI hu hw))

theorem L48 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 48).testBit (u + n * w) = (S48 n m prv u) :=
  (bit_and (j := 48) (i := 47) (k := 15) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L47 hI hu hw) (L15 hI hu hw))

theorem L49 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 49).testBit (u + n * w) = (S49 n m prv u) :=
  (bit_or (j := 49) (i := 46) (k := 48) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L46 hI hu hw) (L48 hI hu hw))

theorem L50 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 50).testBit (u + n * w) = (S50 n m prv u) :=
  (bit_or (j := 50) (i := 44) (k := 49) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L44 hI hu hw) (L49 hI hu hw))

theorem L51 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 51).testBit (u + n * w) = (S51 n m prv u w) :=
  (bit_and (j := 51) (i := 8) (k := 50) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L8 hI hu hw) (L50 hI hu hw))

theorem L52 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 52).testBit (u + n * w) = (S52 n m prv w) :=
  bit_ex1 (j := 52) (i := 51) (by decide) rfl (by decide) hu hw (fun v => (S51 n m prv v w)) (fun v hv => L51 hI hv hw)

theorem L53 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 53).testBit (u + n * w) = (S53 n m prv u w) :=
  (bit_and (j := 53) (i := 52) (k := 9) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L52 hI hu hw) (L9 hI hu hw))

theorem L54 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 54).testBit (u + n * w) = (S54 n m prv u) :=
  bit_ex2 (j := 54) (i := 53) (by decide) rfl (by decide) hu hw (fun v => (S53 n m prv u v)) (fun v hv => L53 hI hu hv)

theorem L55 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 55).testBit (u + n * w) = (S55 n m prv) :=
  (bit_not (j := 55) (i := 4) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L4 hI hu hw))

theorem L56 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 56).testBit (u + n * w) = (S56 n m prv u) :=
  (bit_not (j := 56) (i := 54) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L54 hI hu hw))

theorem L57 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 57).testBit (u + n * w) = (S57 n m prv u) :=
  (bit_and (j := 57) (i := 50) (k := 56) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L50 hI hu hw) (L56 hI hu hw))

theorem L58 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 58).testBit (u + n * w) = (S58 n m prv u) :=
  (bit_and (j := 58) (i := 55) (k := 57) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L55 hI hu hw) (L57 hI hu hw))

theorem L59 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 59).testBit (u + n * w) = (S59 n m prv u) :=
  (bit_not (j := 59) (i := 19) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L19 hI hu hw))

theorem L60 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 60).testBit (u + n * w) = (S60 n m prv u) :=
  (bit_and (j := 60) (i := 58) (k := 59) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L58 hI hu hw) (L59 hI hu hw))

theorem L61 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 61).testBit (u + n * w) = (S61 n m prv u) :=
  (bit_not (j := 61) (i := 23) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L23 hI hu hw))

theorem L62 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 62).testBit (u + n * w) = (S62 n m prv u) :=
  (bit_and (j := 62) (i := 19) (k := 61) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L19 hI hu hw) (L61 hI hu hw))

theorem L63 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 63).testBit (u + n * w) = (S63 n m prv u) :=
  (bit_and (j := 63) (i := 58) (k := 62) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L58 hI hu hw) (L62 hI hu hw))

theorem L64 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 64).testBit (u + n * w) = (S64 n m prv u) :=
  (bit_not (j := 64) (i := 27) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L27 hI hu hw))

theorem L65 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 65).testBit (u + n * w) = (S65 n m prv u) :=
  (bit_and (j := 65) (i := 28) (k := 64) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L28 hI hu hw) (L64 hI hu hw))

theorem L66 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 66).testBit (u + n * w) = (S66 n m prv u) :=
  (bit_and (j := 66) (i := 58) (k := 65) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L58 hI hu hw) (L65 hI hu hw))

theorem L67 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 67).testBit (u + n * w) = (S67 n m prv u) :=
  (bit_and (j := 67) (i := 58) (k := 31) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L58 hI hu hw) (L31 hI hu hw))

theorem L68 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 68).testBit (u + n * w) = (S68 n m prv) :=
  bit_ex1 (j := 68) (i := 67) (by decide) rfl (by decide) hu hw (fun v => (S67 n m prv v)) (fun v hv => L67 hI hv hw)

theorem L69 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 69).testBit (u + n * w) = (S69 n m prv u w) :=
  (bit_and (j := 69) (i := 8) (k := 67) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L8 hI hu hw) (L67 hI hu hw))

theorem L70 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 70).testBit (u + n * w) = (S70 n m prv w) :=
  bit_ex1 (j := 70) (i := 69) (by decide) rfl (by decide) hu hw (fun v => (S69 n m prv v w)) (fun v hv => L69 hI hv hw)

theorem L71 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 71).testBit (u + n * w) = (S71 n m prv u w) :=
  (bit_and (j := 71) (i := 10) (k := 70) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L10 hI hu hw) (L70 hI hu hw))

theorem L72 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 72).testBit (u + n * w) = (S72 n m prv u) :=
  bit_ex2 (j := 72) (i := 71) (by decide) rfl (by decide) hu hw (fun v => (S71 n m prv u v)) (fun v hv => L71 hI hu hv)

theorem L73 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 73).testBit (u + n * w) = (S73 n m prv u) :=
  (bit_and (j := 73) (i := 72) (k := 1) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L72 hI hu hw) (L1 hI hu hw))

theorem L74 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 74).testBit (u + n * w) = (S74 n m prv u) :=
  (bit_and (j := 74) (i := 72) (k := 2) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L72 hI hu hw) (L2 hI hu hw))

theorem L75 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 75).testBit (u + n * w) = (S75 n m prv u) :=
  (bit_and (j := 75) (i := 72) (k := 3) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L72 hI hu hw) (L3 hI hu hw))

theorem L76 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 76).testBit (u + n * w) = (S76 n m prv u) :=
  (bit_or (j := 76) (i := 5) (k := 73) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L5 hI hu hw) (L73 hI hu hw))

theorem L77 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 77).testBit (u + n * w) = (S77 n m prv u w) :=
  (bit_and (j := 77) (i := 8) (k := 5) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L8 hI hu hw) (L5 hI hu hw))

theorem L78 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 78).testBit (u + n * w) = (S78 n m prv w) :=
  bit_ex1 (j := 78) (i := 77) (by decide) rfl (by decide) hu hw (fun v => (S77 n m prv v w)) (fun v hv => L77 hI hv hw)

theorem L79 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 79).testBit (u + n * w) = (S79 n m prv u w) :=
  (bit_and (j := 79) (i := 10) (k := 78) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L10 hI hu hw) (L78 hI hu hw))

theorem L80 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 80).testBit (u + n * w) = (S80 n m prv u) :=
  bit_ex2 (j := 80) (i := 79) (by decide) rfl (by decide) hu hw (fun v => (S79 n m prv u v)) (fun v hv => L79 hI hu hv)

theorem L81 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 81).testBit (u + n * w) = (S81 n m prv u) :=
  (bit_and (j := 81) (i := 11) (k := 80) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L11 hI hu hw) (L80 hI hu hw))

theorem L82 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 82).testBit (u + n * w) = (S82 n m prv u) :=
  (bit_or (j := 82) (i := 76) (k := 81) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L76 hI hu hw) (L81 hI hu hw))

theorem L83 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 83).testBit (u + n * w) = (S83 n m prv u) :=
  (bit_not (j := 83) (i := 5) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L5 hI hu hw))

theorem L84 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 84).testBit (u + n * w) = (S84 n m prv u) :=
  (bit_and (j := 84) (i := 82) (k := 83) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L82 hI hu hw) (L83 hI hu hw))

theorem L85 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 85).testBit (u + n * w) = (S85 n m prv) :=
  bit_ex1 (j := 85) (i := 84) (by decide) rfl (by decide) hu hw (fun v => (S84 n m prv v)) (fun v hv => L84 hI hv hw)

theorem L86 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 86).testBit (u + n * w) = (S86 n m prv u) :=
  (bit_or (j := 86) (i := 6) (k := 73) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L6 hI hu hw) (L73 hI hu hw))

theorem L87 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 87).testBit (u + n * w) = (S87 n m prv u w) :=
  (bit_and (j := 87) (i := 8) (k := 6) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L8 hI hu hw) (L6 hI hu hw))

theorem L88 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 88).testBit (u + n * w) = (S88 n m prv w) :=
  bit_ex1 (j := 88) (i := 87) (by decide) rfl (by decide) hu hw (fun v => (S87 n m prv v w)) (fun v hv => L87 hI hv hw)

theorem L89 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 89).testBit (u + n * w) = (S89 n m prv u w) :=
  (bit_and (j := 89) (i := 10) (k := 88) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L10 hI hu hw) (L88 hI hu hw))

theorem L90 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 90).testBit (u + n * w) = (S90 n m prv u) :=
  bit_ex2 (j := 90) (i := 89) (by decide) rfl (by decide) hu hw (fun v => (S89 n m prv u v)) (fun v hv => L89 hI hu hv)

theorem L91 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 91).testBit (u + n * w) = (S91 n m prv u) :=
  (bit_and (j := 91) (i := 12) (k := 90) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L12 hI hu hw) (L90 hI hu hw))

theorem L92 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 92).testBit (u + n * w) = (S92 n m prv u) :=
  (bit_or (j := 92) (i := 86) (k := 91) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L86 hI hu hw) (L91 hI hu hw))

theorem L93 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 93).testBit (u + n * w) = (S93 n m prv u) :=
  (bit_not (j := 93) (i := 6) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L6 hI hu hw))

theorem L94 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 94).testBit (u + n * w) = (S94 n m prv u) :=
  (bit_and (j := 94) (i := 92) (k := 93) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L92 hI hu hw) (L93 hI hu hw))

theorem L95 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 95).testBit (u + n * w) = (S95 n m prv) :=
  bit_ex1 (j := 95) (i := 94) (by decide) rfl (by decide) hu hw (fun v => (S94 n m prv v)) (fun v hv => L94 hI hv hw)

theorem L96 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 96).testBit (u + n * w) = (S96 n m prv u) :=
  (bit_or (j := 96) (i := 7) (k := 74) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L7 hI hu hw) (L74 hI hu hw))

theorem L97 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 97).testBit (u + n * w) = (S97 n m prv u w) :=
  (bit_and (j := 97) (i := 8) (k := 7) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L8 hI hu hw) (L7 hI hu hw))

theorem L98 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 98).testBit (u + n * w) = (S98 n m prv w) :=
  bit_ex1 (j := 98) (i := 97) (by decide) rfl (by decide) hu hw (fun v => (S97 n m prv v w)) (fun v hv => L97 hI hv hw)

theorem L99 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 99).testBit (u + n * w) = (S99 n m prv u w) :=
  (bit_and (j := 99) (i := 10) (k := 98) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L10 hI hu hw) (L98 hI hu hw))

theorem L100 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 100).testBit (u + n * w) = (S100 n m prv u) :=
  bit_ex2 (j := 100) (i := 99) (by decide) rfl (by decide) hu hw (fun v => (S99 n m prv u v)) (fun v hv => L99 hI hu hv)

theorem L101 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 101).testBit (u + n * w) = (S101 n m prv u) :=
  (bit_and (j := 101) (i := 13) (k := 100) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L13 hI hu hw) (L100 hI hu hw))

theorem L102 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 102).testBit (u + n * w) = (S102 n m prv u) :=
  (bit_or (j := 102) (i := 96) (k := 101) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L96 hI hu hw) (L101 hI hu hw))

theorem L103 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 103).testBit (u + n * w) = (S103 n m prv u) :=
  (bit_not (j := 103) (i := 7) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L7 hI hu hw))

theorem L104 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 104).testBit (u + n * w) = (S104 n m prv u) :=
  (bit_and (j := 104) (i := 102) (k := 103) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L102 hI hu hw) (L103 hI hu hw))

theorem L105 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 105).testBit (u + n * w) = (S105 n m prv) :=
  bit_ex1 (j := 105) (i := 104) (by decide) rfl (by decide) hu hw (fun v => (S104 n m prv v)) (fun v hv => L104 hI hv hw)

theorem L106 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 106).testBit (u + n * w) = (S106 n m prv) :=
  (bit_or (j := 106) (i := 85) (k := 95) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L85 hI hu hw) (L95 hI hu hw))

theorem L107 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 107).testBit (u + n * w) = (S107 n m prv) :=
  (bit_or (j := 107) (i := 106) (k := 105) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L106 hI hu hw) (L105 hI hu hw))

theorem L108 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 108).testBit (u + n * w) = (S108 n m prv) :=
  (bit_not (j := 108) (i := 107) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L107 hI hu hw))

theorem L109 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 109).testBit (u + n * w) = (S109 n m prv) :=
  (bit_and (j := 109) (i := 68) (k := 108) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L68 hI hu hw) (L108 hI hu hw))

theorem L110 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 110).testBit (u + n * w) = (S110 n m prv u) :=
  (bit_and (j := 110) (i := 5) (k := 74) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L5 hI hu hw) (L74 hI hu hw))

theorem L111 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 111).testBit (u + n * w) = (S111 n m prv) :=
  bit_ex1 (j := 111) (i := 110) (by decide) rfl (by decide) hu hw (fun v => (S110 n m prv v)) (fun v hv => L110 hI hv hw)

theorem L112 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 112).testBit (u + n * w) = (S112 n m prv) :=
  (bit_not (j := 112) (i := 111) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L111 hI hu hw))

theorem L113 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 113).testBit (u + n * w) = (S113 n m prv) :=
  (bit_and (j := 113) (i := 109) (k := 112) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L109 hI hu hw) (L112 hI hu hw))

theorem L114 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 114).testBit (u + n * w) = (S114 n m prv) :=
  (bit_not (j := 114) (i := 113) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L113 hI hu hw))

theorem L115 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 115).testBit (u + n * w) = (S115 n m prv) :=
  (bit_and (j := 115) (i := 109) (k := 114) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L109 hI hu hw) (L114 hI hu hw))

theorem L116 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 116).testBit (u + n * w) = (S116 n m prv u) :=
  (bit_and (j := 116) (i := 6) (k := 75) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L6 hI hu hw) (L75 hI hu hw))

theorem L117 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 117).testBit (u + n * w) = (S117 n m prv) :=
  bit_ex1 (j := 117) (i := 116) (by decide) rfl (by decide) hu hw (fun v => (S116 n m prv v)) (fun v hv => L116 hI hv hw)

theorem L118 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 118).testBit (u + n * w) = (S118 n m prv) :=
  (bit_not (j := 118) (i := 117) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L117 hI hu hw))

theorem L119 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 119).testBit (u + n * w) = (S119 n m prv) :=
  (bit_and (j := 119) (i := 115) (k := 118) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L115 hI hu hw) (L118 hI hu hw))

theorem L120 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 120).testBit (u + n * w) = (S120 n m prv) :=
  (bit_not (j := 120) (i := 119) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L119 hI hu hw))

theorem L121 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 121).testBit (u + n * w) = (S121 n m prv) :=
  (bit_and (j := 121) (i := 114) (k := 120) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L114 hI hu hw) (L120 hI hu hw))

theorem L122 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 122).testBit (u + n * w) = (S122 n m prv) :=
  (bit_and (j := 122) (i := 109) (k := 121) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L109 hI hu hw) (L121 hI hu hw))

theorem L123 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 123).testBit (u + n * w) = (S123 n m prv u) :=
  (bit_and (j := 123) (i := 7) (k := 75) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L7 hI hu hw) (L75 hI hu hw))

theorem L124 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 124).testBit (u + n * w) = (S124 n m prv) :=
  bit_ex1 (j := 124) (i := 123) (by decide) rfl (by decide) hu hw (fun v => (S123 n m prv v)) (fun v hv => L123 hI hv hw)

theorem L125 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 125).testBit (u + n * w) = (S125 n m prv) :=
  (bit_not (j := 125) (i := 124) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L124 hI hu hw))

theorem L126 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 126).testBit (u + n * w) = (S126 n m prv) :=
  (bit_and (j := 126) (i := 122) (k := 125) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L122 hI hu hw) (L125 hI hu hw))

theorem L127 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 127).testBit (u + n * w) = (S127 n m prv) :=
  (bit_not (j := 127) (i := 126) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L126 hI hu hw))

theorem L128 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 128).testBit (u + n * w) = (S128 n m prv) :=
  (bit_and (j := 128) (i := 121) (k := 127) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L121 hI hu hw) (L127 hI hu hw))

theorem L129 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 129).testBit (u + n * w) = (S129 n m prv) :=
  (bit_and (j := 129) (i := 109) (k := 128) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L109 hI hu hw) (L128 hI hu hw))

theorem L130 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 130).testBit (u + n * w) = (S130 n m prv u) :=
  (bit_and (j := 130) (i := 113) (k := 5) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L113 hI hu hw) (L5 hI hu hw))

theorem L131 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 131).testBit (u + n * w) = (S131 n m prv u) :=
  (bit_and (j := 131) (i := 119) (k := 6) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L119 hI hu hw) (L6 hI hu hw))

theorem L132 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 132).testBit (u + n * w) = (S132 n m prv u) :=
  (bit_and (j := 132) (i := 126) (k := 7) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L126 hI hu hw) (L7 hI hu hw))

theorem L133 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 133).testBit (u + n * w) = (S133 n m prv u) :=
  (bit_or (j := 133) (i := 130) (k := 131) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L130 hI hu hw) (L131 hI hu hw))

theorem L134 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 134).testBit (u + n * w) = (S134 n m prv u) :=
  (bit_not (j := 134) (i := 133) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L133 hI hu hw))

theorem L135 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 135).testBit (u + n * w) = (S135 n m prv u) :=
  (bit_and (j := 135) (i := 1) (k := 134) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L1 hI hu hw) (L134 hI hu hw))

theorem L136 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 136).testBit (u + n * w) = (S136 n m prv u) :=
  (bit_and (j := 136) (i := 2) (k := 130) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L2 hI hu hw) (L130 hI hu hw))

theorem L137 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 137).testBit (u + n * w) = (S137 n m prv u) :=
  (bit_or (j := 137) (i := 135) (k := 136) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L135 hI hu hw) (L136 hI hu hw))

theorem L138 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 138).testBit (u + n * w) = (S138 n m prv u) :=
  (bit_and (j := 138) (i := 3) (k := 131) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L3 hI hu hw) (L131 hI hu hw))

theorem L139 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 139).testBit (u + n * w) = (S139 n m prv u) :=
  (bit_or (j := 139) (i := 137) (k := 138) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L137 hI hu hw) (L138 hI hu hw))

theorem L140 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 140).testBit (u + n * w) = (S140 n m prv) :=
  (bit_or (j := 140) (i := 113) (k := 119) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L113 hI hu hw) (L119 hI hu hw))

theorem L141 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 141).testBit (u + n * w) = (S141 n m prv u) :=
  (bit_and (j := 141) (i := 140) (k := 67) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L140 hI hu hw) (L67 hI hu hw))

theorem L142 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 142).testBit (u + n * w) = (S142 n m prv u) :=
  (bit_or (j := 142) (i := 60) (k := 141) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L60 hI hu hw) (L141 hI hu hw))

theorem L143 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 143).testBit (u + n * w) = (S143 n m prv u) :=
  (bit_or (j := 143) (i := 139) (k := 142) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L139 hI hu hw) (L142 hI hu hw))

theorem L144 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 144).testBit (u + n * w) = (S144 n m prv u) :=
  (bit_or (j := 144) (i := 130) (k := 132) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L130 hI hu hw) (L132 hI hu hw))

theorem L145 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 145).testBit (u + n * w) = (S145 n m prv u) :=
  (bit_not (j := 145) (i := 144) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L144 hI hu hw))

theorem L146 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 146).testBit (u + n * w) = (S146 n m prv u) :=
  (bit_and (j := 146) (i := 2) (k := 145) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L2 hI hu hw) (L145 hI hu hw))

theorem L147 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 147).testBit (u + n * w) = (S147 n m prv u) :=
  (bit_and (j := 147) (i := 1) (k := 130) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L1 hI hu hw) (L130 hI hu hw))

theorem L148 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 148).testBit (u + n * w) = (S148 n m prv u) :=
  (bit_or (j := 148) (i := 146) (k := 147) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L146 hI hu hw) (L147 hI hu hw))

theorem L149 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 149).testBit (u + n * w) = (S149 n m prv u) :=
  (bit_and (j := 149) (i := 3) (k := 132) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L3 hI hu hw) (L132 hI hu hw))

theorem L150 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 150).testBit (u + n * w) = (S150 n m prv u) :=
  (bit_or (j := 150) (i := 148) (k := 149) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L148 hI hu hw) (L149 hI hu hw))

theorem L151 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 151).testBit (u + n * w) = (S151 n m prv u) :=
  (bit_and (j := 151) (i := 126) (k := 67) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L126 hI hu hw) (L67 hI hu hw))

theorem L152 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 152).testBit (u + n * w) = (S152 n m prv u) :=
  (bit_or (j := 152) (i := 63) (k := 151) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L63 hI hu hw) (L151 hI hu hw))

theorem L153 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 153).testBit (u + n * w) = (S153 n m prv u) :=
  (bit_or (j := 153) (i := 150) (k := 152) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L150 hI hu hw) (L152 hI hu hw))

theorem L154 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 154).testBit (u + n * w) = (S154 n m prv u) :=
  (bit_or (j := 154) (i := 131) (k := 132) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L131 hI hu hw) (L132 hI hu hw))

theorem L155 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 155).testBit (u + n * w) = (S155 n m prv u) :=
  (bit_not (j := 155) (i := 154) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L154 hI hu hw))

theorem L156 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 156).testBit (u + n * w) = (S156 n m prv u) :=
  (bit_and (j := 156) (i := 3) (k := 155) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L3 hI hu hw) (L155 hI hu hw))

theorem L157 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 157).testBit (u + n * w) = (S157 n m prv u) :=
  (bit_and (j := 157) (i := 1) (k := 131) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L1 hI hu hw) (L131 hI hu hw))

theorem L158 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 158).testBit (u + n * w) = (S158 n m prv u) :=
  (bit_or (j := 158) (i := 156) (k := 157) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L156 hI hu hw) (L157 hI hu hw))

theorem L159 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 159).testBit (u + n * w) = (S159 n m prv u) :=
  (bit_and (j := 159) (i := 2) (k := 132) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L2 hI hu hw) (L132 hI hu hw))

theorem L160 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 160).testBit (u + n * w) = (S160 n m prv u) :=
  (bit_or (j := 160) (i := 158) (k := 159) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L158 hI hu hw) (L159 hI hu hw))

theorem L161 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 161).testBit (u + n * w) = (S161 n m prv u) :=
  (bit_or (j := 161) (i := 160) (k := 66) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L160 hI hu hw) (L66 hI hu hw))

theorem L162 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 162).testBit (u + n * w) = (S162 n m prv) :=
  (bit_or (j := 162) (i := 4) (k := 129) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L4 hI hu hw) (L129 hI hu hw))

theorem L163 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 163).testBit (u + n * w) = (S163 n m prv) :=
  (bit_and (j := 163) (i := 68) (k := 107) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L68 hI hu hw) (L107 hI hu hw))

theorem L164 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 164).testBit (u + n * w) = (S164 n m prv u) :=
  (bit_and (j := 164) (i := 163) (k := 82) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L163 hI hu hw) (L82 hI hu hw))

theorem L165 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 165).testBit (u + n * w) = (S165 n m prv u) :=
  (bit_and (j := 165) (i := 163) (k := 92) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L163 hI hu hw) (L92 hI hu hw))

theorem L166 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 166).testBit (u + n * w) = (S166 n m prv u) :=
  (bit_and (j := 166) (i := 163) (k := 102) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L163 hI hu hw) (L102 hI hu hw))

theorem L167 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 167).testBit (u + n * w) = (S167 n m prv) :=
  (bit_not (j := 167) (i := 162) (by decide) rfl (by decide) hu hw).trans (congrArg (!·) (L162 hI hu hw))

theorem L168 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 168).testBit (u + n * w) = (S168 n m prv u) :=
  (bit_or (j := 168) (i := 143) (k := 153) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L143 hI hu hw) (L153 hI hu hw))

theorem L169 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 169).testBit (u + n * w) = (S169 n m prv u) :=
  (bit_or (j := 169) (i := 168) (k := 161) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· || ·) (L168 hI hu hw) (L161 hI hu hw))

theorem L170 (hI : Inv n m prv) {u w : ℕ} (hu : u < n) (hw : w < n) :
    (getRel (R n m prv) 170).testBit (u + n * w) = (S170 n m prv u) :=
  (bit_and (j := 170) (i := 167) (k := 169) (by decide) rfl (by decide) (by decide) _).trans (congrArg₂ (· && ·) (L167 hI hu hw) (L169 hI hu hw))

end rules

theorem any_intro {n : ℕ} {p : ℕ → Bool} {v : ℕ} (hv : v < n) (h : p v = true) :
    (List.range n).any p = true :=
  List.any_eq_true.mpr ⟨v, List.mem_range.mpr hv, h⟩

theorem any_elim {n : ℕ} {p : ℕ → Bool} (h : (List.range n).any p = true) :
    ∃ v < n, p v = true := by
  obtain ⟨v, hv, h⟩ := List.any_eq_true.mp h
  exact ⟨v, List.mem_range.mp hv, h⟩

theorem no_any {n : ℕ} {p : ℕ → Bool} (h : (List.range n).any p = false) {x : ℕ} (hx : x < n) :
    p x = false := by
  cases hp : p x
  · rfl
  · rw [any_intro hx hp] at h; exact absurd h (by simp)

theorem any_sel (n w : ℕ) (p : ℕ → Bool) :
    (List.range n).any (fun v => (v == w) && p v) = (decide (w < n) && p w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, rfl, h⟩; exact ⟨hv, h⟩
  · rintro ⟨hw, h⟩; exact ⟨w, hw, rfl, h⟩

theorem adj_irrefl (m u : ℕ) : adj m u u = false := by simp [adj]

theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem pureA : ∀ a b c d e : Bool, ((a && !((b || c) || d)) && !e) = true →
    a = true ∧ b = false ∧ e = false := by decide
theorem pureB : ∀ a b c d f g : Bool, (((a && !((b || c) || d)) && !f) && !g) = true →
    a = true ∧ c = false ∧ f = false ∧ g = false := by decide
theorem pureC : ∀ a b c d f g e : Bool, (((a && !((b || c) || d)) && (!f && !g)) && !e) = true →
    a = true ∧ d = false ∧ f = false ∧ g = false ∧ e = false := by decide
theorem pureClos : ∀ q a p1 p2 nb : Bool,
    (((q || (a && p1)) || ((p1 || p2) && nb)) && !q) = false →
    ((p1 || p2) = true → nb = true → q = true) ∧ (a = true → p1 = true → q = true) := by decide
theorem pureGuard : ∀ q a y : Bool, (q && (a && y)) = false →
    q = true → a = true → y = true → False := by decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem swap_pair : ∀ xu yu qu zu xv yv qv zv : Bool,
    ¬(xu = true ∧ xv = true) → ¬(yu = true ∧ yv = true) →
    ((xu || yu) = true → qv = true → qu = true) → ((xv || yv) = true → qu = true → qv = true) →
    (zv = true → xu = true → qu = true) → (zu = true → xv = true → qv = true) →
    (qu = true → zv = true → yu = true → False) → (qv = true → zu = true → yv = true → False) →
    ¬(zu = true ∧ zv = true) →
    ¬((((xu && !qu) || (yu && qu)) || zu) = true ∧ (((xv && !qv) || (yv && qv)) || zv) = true) ∧
    ¬(((yu && !qu) || (xu && qu)) = true ∧ ((yv && !qv) || (xv && qv)) = true) := by decide

theorem none_pair : ∀ xu wu xv wv : Bool,
    ¬(xu = true ∧ xv = true) → (wu = true → xv = true → False) → (wv = true → xu = true → False) →
    ¬(wu = true ∧ wv = true) → ¬((xu || wu) = true ∧ (xv || wv) = true) := by decide

def form1 (A Bo s1 s2 s3 s5 s6 s60 s67 : Bool) : Bool :=
  (((s1 && !((A && s5) || (Bo && s6))) || (s2 && (A && s5))) || (s3 && (Bo && s6))) ||
    (s60 || ((A || Bo) && s67))
def form2 (A C s1 s2 s3 s5 s7 s63 s67 : Bool) : Bool :=
  (((s2 && !((A && s5) || (C && s7))) || (s1 && (A && s5))) || (s3 && (C && s7))) ||
    (s63 || (C && s67))
def form3 (Bo C s1 s2 s3 s6 s7 s66 : Bool) : Bool :=
  (((s3 && !((Bo && s6) || (C && s7))) || (s1 && (Bo && s6))) || (s2 && (C && s7))) || s66

theorem nf1A : ∀ s1 s2 s3 s5 s6 s67 : Bool,
    form1 true false s1 s2 s3 s5 s6 false s67 = (((s1 && !s5) || (s2 && s5)) || s67) := by decide
theorem nf2A : ∀ s1 s2 s3 s5 s7 s67 : Bool,
    form2 true false s1 s2 s3 s5 s7 false s67 = ((s2 && !s5) || (s1 && s5)) := by decide
theorem nf3A : ∀ s1 s2 s3 s6 s7 : Bool, form3 false false s1 s2 s3 s6 s7 false = s3 := by decide
theorem nf1B : ∀ s1 s2 s3 s5 s6 s67 : Bool,
    form1 false true s1 s2 s3 s5 s6 false s67 = (((s1 && !s6) || (s3 && s6)) || s67) := by decide
theorem nf2B : ∀ s1 s2 s3 s5 s7 s67 : Bool,
    form2 false false s1 s2 s3 s5 s7 false s67 = s2 := by decide
theorem nf3B : ∀ s1 s2 s3 s6 s7 : Bool,
    form3 true false s1 s2 s3 s6 s7 false = ((s3 && !s6) || (s1 && s6)) := by decide
theorem nf1C : ∀ s1 s2 s3 s5 s6 s67 : Bool,
    form1 false false s1 s2 s3 s5 s6 false s67 = s1 := by decide
theorem nf2C : ∀ s1 s2 s3 s5 s7 s67 : Bool,
    form2 false true s1 s2 s3 s5 s7 false s67 = (((s2 && !s7) || (s3 && s7)) || s67) := by decide
theorem nf3C : ∀ s1 s2 s3 s6 s7 : Bool,
    form3 false true s1 s2 s3 s6 s7 false = ((s3 && !s7) || (s2 && s7)) := by decide
theorem nf1N : ∀ s1 s2 s3 s5 s6 s60 s67 : Bool,
    form1 false false s1 s2 s3 s5 s6 s60 s67 = (s1 || s60) := by decide
theorem nf2N : ∀ s1 s2 s3 s5 s7 s63 s67 : Bool,
    form2 false false s1 s2 s3 s5 s7 s63 s67 = (s2 || s63) := by decide
theorem nf3N : ∀ s1 s2 s3 s6 s7 s66 : Bool,
    form3 false false s1 s2 s3 s6 s7 s66 = (s3 || s66) := by decide

section sem
variable {n m : ℕ} {prv : List ℕ}

theorem c17 (w : ℕ) : S17 n m prv w = (decide (w < n) && S1 n m prv w) := any_sel n w _
theorem c21 (w : ℕ) : S21 n m prv w = (decide (w < n) && S2 n m prv w) := any_sel n w _
theorem c25 (w : ℕ) : S25 n m prv w = (decide (w < n) && S3 n m prv w) := any_sel n w _
theorem c52 (w : ℕ) : S52 n m prv w = (decide (w < n) && S50 n m prv w) := any_sel n w _
theorem c70 (w : ℕ) : S70 n m prv w = (decide (w < n) && S67 n m prv w) := any_sel n w _
theorem c78 (w : ℕ) : S78 n m prv w = (decide (w < n) && S5 n m prv w) := any_sel n w _
theorem c88 (w : ℕ) : S88 n m prv w = (decide (w < n) && S6 n m prv w) := any_sel n w _
theorem c98 (w : ℕ) : S98 n m prv w = (decide (w < n) && S7 n m prv w) := any_sel n w _

theorem nb19 {u v : ℕ} (hv : v < n) (ha : adj m u v = true) (h : S1 n m prv v = true) :
    S19 n m prv u = true := by
  unfold S19; exact any_intro hv (by unfold S18 S10; rw [c17]; simp [ha, h, hv])
theorem nb23 {u v : ℕ} (hv : v < n) (ha : adj m u v = true) (h : S2 n m prv v = true) :
    S23 n m prv u = true := by
  unfold S23; exact any_intro hv (by unfold S22 S10; rw [c21]; simp [ha, h, hv])
theorem nb27 {u v : ℕ} (hv : v < n) (ha : adj m u v = true) (h : S3 n m prv v = true) :
    S27 n m prv u = true := by
  unfold S27; exact any_intro hv (by unfold S26 S10; rw [c25]; simp [ha, h, hv])
theorem nb72 {u v : ℕ} (hv : v < n) (ha : adj m u v = true) (h : S67 n m prv v = true) :
    S72 n m prv u = true := by
  unfold S72; exact any_intro hv (by unfold S71 S10; rw [c70]; simp [ha, h, hv])
theorem nb80 {u v : ℕ} (hv : v < n) (ha : adj m u v = true) (h : S5 n m prv v = true) :
    S80 n m prv u = true := by
  unfold S80; exact any_intro hv (by unfold S79 S10; rw [c78]; simp [ha, h, hv])
theorem nb90 {u v : ℕ} (hv : v < n) (ha : adj m u v = true) (h : S6 n m prv v = true) :
    S90 n m prv u = true := by
  unfold S90; exact any_intro hv (by unfold S89 S10; rw [c88]; simp [ha, h, hv])
theorem nb100 {u v : ℕ} (hv : v < n) (ha : adj m u v = true) (h : S7 n m prv v = true) :
    S100 n m prv u = true := by
  unfold S100; exact any_intro hv (by unfold S99 S10; rw [c98]; simp [ha, h, hv])

theorem f58 {x : ℕ} (h : S58 n m prv x = true) :
    S50 n m prv x = true ∧ S54 n m prv x = false := by
  have e : S58 n m prv x = (!S4 n m prv && (S50 n m prv x && !S54 n m prv x)) := rfl
  rw [e] at h
  revert h; cases S4 n m prv <;> cases S50 n m prv x <;> cases S54 n m prv x <;> decide

theorem uniq58 {a b : ℕ} (ha : a < n) (hb : b < n) (h1 : S58 n m prv a = true)
    (h2 : S58 n m prv b = true) : a = b := by
  have key : ∀ a b, a < n → b < n → S58 n m prv a = true → S58 n m prv b = true → ¬ a < b := by
    intro a b ha hb h1 h2 hab
    have h54 : S54 n m prv b = true := by
      unfold S54; exact any_intro ha (by unfold S53 S9; rw [c52]; simp [ha, hab, (f58 h1).1])
    rw [(f58 h2).2] at h54; exact absurd h54 (by simp)
  rcases lt_trichotomy a b with h | h | h
  · exact absurd h (key a b ha hb h1 h2)
  · exact h
  · exact absurd h (key b a hb ha h2 h1)

theorem f60 {x : ℕ} (h : S60 n m prv x = true) : S58 n m prv x = true ∧ S19 n m prv x = false := by
  have e : S60 n m prv x = (S58 n m prv x && !S19 n m prv x) := rfl
  rw [e] at h; revert h; cases S58 n m prv x <;> cases S19 n m prv x <;> decide
theorem f63 {x : ℕ} (h : S63 n m prv x = true) : S58 n m prv x = true ∧ S23 n m prv x = false := by
  have e : S63 n m prv x = (S58 n m prv x && (S19 n m prv x && !S23 n m prv x)) := rfl
  rw [e] at h; revert h
  cases S58 n m prv x <;> cases S19 n m prv x <;> cases S23 n m prv x <;> decide
theorem f66 {x : ℕ} (h : S66 n m prv x = true) : S58 n m prv x = true ∧ S27 n m prv x = false := by
  have e : S66 n m prv x =
      (S58 n m prv x && ((S19 n m prv x && S23 n m prv x) && !S27 n m prv x)) := rfl
  rw [e] at h; revert h
  cases S58 n m prv x <;> cases S19 n m prv x <;> cases S23 n m prv x <;> cases S27 n m prv x <;>
    decide
theorem f67 {x : ℕ} (h : S67 n m prv x = true) :
    S58 n m prv x = true ∧ S19 n m prv x = true ∧ S23 n m prv x = true ∧ S27 n m prv x = true := by
  have e : S67 n m prv x =
      (S58 n m prv x && ((S19 n m prv x && S23 n m prv x) && S27 n m prv x)) := rfl
  rw [e] at h; revert h
  cases S58 n m prv x <;> cases S19 n m prv x <;> cases S23 n m prv x <;> cases S27 n m prv x <;>
    decide

theorem sel_blocked (hB : S68 n m prv = true) {x : ℕ} (hx : x < n) (h : S58 n m prv x = true) :
    S67 n m prv x = true := by
  obtain ⟨s, hs, h67⟩ := any_elim (p := fun v => S67 n m prv v) hB
  rw [uniq58 hx hs h (f67 h67).1]; exact h67

theorem no60 (hB : S68 n m prv = true) {x : ℕ} (hx : x < n) : S60 n m prv x = false := by
  cases h : S60 n m prv x
  · rfl
  · have := f60 h; have := (f67 (sel_blocked hB hx this.1)).2.1; simp_all
theorem no63 (hB : S68 n m prv = true) {x : ℕ} (hx : x < n) : S63 n m prv x = false := by
  cases h : S63 n m prv x
  · rfl
  · have := f63 h; have := (f67 (sel_blocked hB hx this.1)).2.2.1; simp_all
theorem no66 (hB : S68 n m prv = true) {x : ℕ} (hx : x < n) : S66 n m prv x = false := by
  cases h : S66 n m prv x
  · rfl
  · have := f66 h; have := (f67 (sel_blocked hB hx this.1)).2.2.2; simp_all

theorem sem_pair (hI : Inv n m prv) {u v : ℕ} (hu : u < n) (hv : v < n) (hadj : adj m u v = true) :
    ¬(S143 n m prv u = true ∧ S143 n m prv v = true) ∧
    ¬(S153 n m prv u = true ∧ S153 n m prv v = true) ∧
    ¬(S161 n m prv u = true ∧ S161 n m prv v = true) := by
  have hadj' : adj m v u = true := by rw [adj_symm]; exact hadj
  have hne : u ≠ v := by rintro rfl; rw [adj_irrefl] at hadj; exact absurd hadj (by simp)
  have i1 : ¬(S1 n m prv u = true ∧ S1 n m prv v = true) := hI.b143 u v hu hv hadj
  have i2 : ¬(S2 n m prv u = true ∧ S2 n m prv v = true) := hI.b153 u v hu hv hadj
  have i3 : ¬(S3 n m prv u = true ∧ S3 n m prv v = true) := hI.b161 u v hu hv hadj
  have e1 : ∀ x, S143 n m prv x = form1 (S113 n m prv) (S119 n m prv) (S1 n m prv x)
      (S2 n m prv x) (S3 n m prv x) (S5 n m prv x) (S6 n m prv x) (S60 n m prv x)
      (S67 n m prv x) := fun x => rfl
  have e2 : ∀ x, S153 n m prv x = form2 (S113 n m prv) (S126 n m prv) (S1 n m prv x)
      (S2 n m prv x) (S3 n m prv x) (S5 n m prv x) (S7 n m prv x) (S63 n m prv x)
      (S67 n m prv x) := fun x => rfl
  have e3 : ∀ x, S161 n m prv x = form3 (S119 n m prv) (S126 n m prv) (S1 n m prv x)
      (S2 n m prv x) (S3 n m prv x) (S6 n m prv x) (S7 n m prv x) (S66 n m prv x) := fun x => rfl
  have zz : ¬(S67 n m prv u = true ∧ S67 n m prv v = true) :=
    fun ⟨a, b⟩ => hne (uniq58 hu hv (f67 a).1 (f67 b).1)
  have hBC := pureB (S68 n m prv) (S85 n m prv) (S95 n m prv) (S105 n m prv) (S113 n m prv)
    (S117 n m prv)
  have hCC := pureC (S68 n m prv) (S85 n m prv) (S95 n m prv) (S105 n m prv) (S113 n m prv)
    (S119 n m prv) (S124 n m prv)
  have hAC := pureA (S68 n m prv) (S85 n m prv) (S95 n m prv) (S105 n m prv) (S111 n m prv)
  rw [e1 u, e1 v, e2 u, e2 v, e3 u, e3 v]
  cases hA : S113 n m prv
  · cases hB : S119 n m prv
    · cases hC : S126 n m prv
      ·
        rw [nf1N, nf1N, nf2N, nf2N, nf3N, nf3N]
        refine ⟨none_pair _ _ _ _ i1 ?_ ?_ ?_, none_pair _ _ _ _ i2 ?_ ?_ ?_,
          none_pair _ _ _ _ i3 ?_ ?_ ?_⟩
        · intro h1 h2; have := (f60 h1).2; rw [nb19 hv hadj h2] at this; exact absurd this (by simp)
        · intro h1 h2; have := (f60 h1).2; rw [nb19 hu hadj' h2] at this; exact absurd this (by simp)
        · exact fun ⟨a, b⟩ => hne (uniq58 hu hv (f60 a).1 (f60 b).1)
        · intro h1 h2; have := (f63 h1).2; rw [nb23 hv hadj h2] at this; exact absurd this (by simp)
        · intro h1 h2; have := (f63 h1).2; rw [nb23 hu hadj' h2] at this; exact absurd this (by simp)
        · exact fun ⟨a, b⟩ => hne (uniq58 hu hv (f63 a).1 (f63 b).1)
        · intro h1 h2; have := (f66 h1).2; rw [nb27 hv hadj h2] at this; exact absurd this (by simp)
        · intro h1 h2; have := (f66 h1).2; rw [nb27 hu hadj' h2] at this; exact absurd this (by simp)
        · exact fun ⟨a, b⟩ => hne (uniq58 hu hv (f66 a).1 (f66 b).1)
      ·
        obtain ⟨hB68, h105, -, -, h124⟩ := hCC hC
        rw [no60 hB68 hu, no60 hB68 hv, no63 hB68 hu, no63 hB68 hv, no66 hB68 hu, no66 hB68 hv,
          nf1C, nf1C, nf2C, nf2C, nf3C, nf3C]
        have cu := pureClos _ _ _ _ _ (no_any (p := S104 n m prv) h105 hu)
        have cv := pureClos _ _ _ _ _ (no_any (p := S104 n m prv) h105 hv)
        have gu := pureGuard _ _ _ (no_any (p := S123 n m prv) h124 hu)
        have gv := pureGuard _ _ _ (no_any (p := S123 n m prv) h124 hv)
        have sp := swap_pair (S2 n m prv u) (S3 n m prv u) (S7 n m prv u) (S67 n m prv u)
          (S2 n m prv v) (S3 n m prv v) (S7 n m prv v) (S67 n m prv v) i2 i3
          (fun h1 h2 => cu.1 h1 (nb100 hv hadj h2)) (fun h1 h2 => cv.1 h1 (nb100 hu hadj' h2))
          (fun h1 h2 => cu.2 (nb72 hv hadj h1) h2) (fun h1 h2 => cv.2 (nb72 hu hadj' h1) h2)
          (fun h1 h2 h3 => gu h1 (nb72 hv hadj h2) h3) (fun h1 h2 h3 => gv h1 (nb72 hu hadj' h2) h3)
          zz
        exact ⟨i1, sp.1, sp.2⟩
    ·
      obtain ⟨hB68, h95, -, h117⟩ := hBC hB
      have hC : S126 n m prv = false := by
        cases h : S126 n m prv
        · rfl
        · have := (hCC h).2.2.2.1; rw [hB] at this; exact absurd this (by simp)
      rw [hC, no60 hB68 hu, no60 hB68 hv, no63 hB68 hu, no63 hB68 hv, no66 hB68 hu, no66 hB68 hv,
        nf1B, nf1B, nf2B, nf2B, nf3B, nf3B]
      have cu := pureClos _ _ _ _ _ (no_any (p := S94 n m prv) h95 hu)
      have cv := pureClos _ _ _ _ _ (no_any (p := S94 n m prv) h95 hv)
      have gu := pureGuard _ _ _ (no_any (p := S116 n m prv) h117 hu)
      have gv := pureGuard _ _ _ (no_any (p := S116 n m prv) h117 hv)
      have sp := swap_pair (S1 n m prv u) (S3 n m prv u) (S6 n m prv u) (S67 n m prv u)
        (S1 n m prv v) (S3 n m prv v) (S6 n m prv v) (S67 n m prv v) i1 i3
        (fun h1 h2 => cu.1 h1 (nb90 hv hadj h2)) (fun h1 h2 => cv.1 h1 (nb90 hu hadj' h2))
        (fun h1 h2 => cu.2 (nb72 hv hadj h1) h2) (fun h1 h2 => cv.2 (nb72 hu hadj' h1) h2)
        (fun h1 h2 h3 => gu h1 (nb72 hv hadj h2) h3) (fun h1 h2 h3 => gv h1 (nb72 hu hadj' h2) h3)
        zz
      exact ⟨sp.1, i2, sp.2⟩
  ·
    obtain ⟨hB68, h85, h111⟩ := hAC hA
    have hB : S119 n m prv = false := by
      cases h : S119 n m prv
      · rfl
      · have := (hBC h).2.2.1; rw [hA] at this; exact absurd this (by simp)
    have hC : S126 n m prv = false := by
      cases h : S126 n m prv
      · rfl
      · have := (hCC h).2.2.1; rw [hA] at this; exact absurd this (by simp)
    rw [hB, hC, no60 hB68 hu, no60 hB68 hv, no63 hB68 hu, no63 hB68 hv, no66 hB68 hu, no66 hB68 hv,
      nf1A, nf1A, nf2A, nf2A, nf3A, nf3A]
    have cu := pureClos _ _ _ _ _ (no_any (p := S84 n m prv) h85 hu)
    have cv := pureClos _ _ _ _ _ (no_any (p := S84 n m prv) h85 hv)
    have gu := pureGuard _ _ _ (no_any (p := S110 n m prv) h111 hu)
    have gv := pureGuard _ _ _ (no_any (p := S110 n m prv) h111 hv)
    have sp := swap_pair (S1 n m prv u) (S2 n m prv u) (S5 n m prv u) (S67 n m prv u)
      (S1 n m prv v) (S2 n m prv v) (S5 n m prv v) (S67 n m prv v) i1 i2
      (fun h1 h2 => cu.1 h1 (nb80 hv hadj h2)) (fun h1 h2 => cv.1 h1 (nb80 hu hadj' h2))
      (fun h1 h2 => cu.2 (nb72 hv hadj h1) h2) (fun h1 h2 => cv.2 (nb72 hu hadj' h1) h2)
      (fun h1 h2 h3 => gu h1 (nb72 hv hadj h2) h3) (fun h1 h2 h3 => gv h1 (nb72 hu hadj' h2) h3)
      zz
    exact ⟨sp.1, sp.2, i3⟩

end sem

section step
variable {n m : ℕ} {prv : List ℕ}

theorem inv_step (hI : Inv n m prv) : Inv n m (R n m prv) := by
  have z : ∀ (j x : ℕ), (getRel (R n m prv) j).testBit x =
      (getRel (R n m prv) j).testBit (x + n * 0) := by intro j x; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u w hu hw; rw [z 143 u, L143 hI hu hw, L143 hI hu (by omega : 0 < n)]
  · intro u w hu hw; rw [z 153 u, L153 hI hu hw, L153 hI hu (by omega : 0 < n)]
  · intro u w hu hw; rw [z 161 u, L161 hI hu hw, L161 hI hu (by omega : 0 < n)]
  · intro u w hu hw; rw [z 164 u, L164 hI hu hw, L164 hI hu (by omega : 0 < n)]
  · intro u w hu hw; rw [z 165 u, L165 hI hu hw, L165 hI hu (by omega : 0 < n)]
  · intro u w hu hw; rw [z 166 u, L166 hI hu hw, L166 hI hu (by omega : 0 < n)]
  · intro u w hu hw
    rw [z 162 0, L162 hI hu hw, L162 hI (by omega : 0 < n) (by omega : 0 < n)]
  · intro u v hu hv hadj
    rw [z 143 u, z 143 v, L143 hI hu (by omega : 0 < n), L143 hI hv (by omega : 0 < n)]
    exact (sem_pair hI hu hv hadj).1
  · intro u v hu hv hadj
    rw [z 153 u, z 153 v, L153 hI hu (by omega : 0 < n), L153 hI hv (by omega : 0 < n)]
    exact (sem_pair hI hu hv hadj).2.1
  · intro u v hu hv hadj
    rw [z 161 u, z 161 v, L161 hI hu (by omega : 0 < n), L161 hI hv (by omega : 0 < n)]
    exact (sem_pair hI hu hv hadj).2.2
  · intro u hu h
    have h0 : 0 < n := by omega
    rw [z 170 u, L170 hI hu h0] at h
    rw [z 143 u, z 153 u, z 161 u, L143 hI hu h0, L153 hI hu h0, L161 hI hu h0]
    have e : S170 n m prv u =
        (S167 n m prv && ((S143 n m prv u || S153 n m prv u) || S161 n m prv u)) := rfl
    rw [e, Bool.and_eq_true] at h
    exact h.2

end step

theorem getRel_zero (i : ℕ) : getRel (T.map fun _ => 0) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : (T.map fun _ => (0 : ℕ))[i - 1]? with
  | none => rfl
  | some v =>
    have hv := List.mem_of_getElem? h
    simp at hv
    simp [hv.2]

theorem inv_zero {n m : ℕ} : Inv n m (T.map fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros; simp only [getRel_zero, Nat.zero_testBit] at *
  all_goals simp_all

theorem inv_iter {n m : ℕ} : ∀ (k : ℕ) (s : List ℕ), Inv n m s → Inv n m (iter n 2 m T k s)
  | 0, _, h => h
  | k + 1, _, h => inv_iter k _ (inv_step h)

theorem dig_encode3 (n : ℕ) (col : ℕ → ℕ) (hcol : ∀ i < n, col i < 3) :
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

theorem threeCol_of_coloring (n m : ℕ) (col : ℕ → ℕ)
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

set_option maxRecDepth 100000 in
theorem wf : WellFormed 2 true T = true := by decide

theorem main (n m : ℕ) (hn : 1 ≤ n) (h : answer n 2 m T = true) : threeCol n m = true := by
  have hI : Inv n m (iter n 2 m T (T.length * n ^ 2) (T.map fun _ => 0)) := inv_iter _ _ inv_zero
  have hfull : getRel (iter n 2 m T (T.length * n ^ 2) (T.map fun _ => 0)) T.length =
      2 ^ (n ^ 2) - 1 := by
    unfold answer at h; simpa using h
  generalize iter n 2 m T (T.length * n ^ 2) (T.map fun _ => 0) = s at hI hfull
  rw [T_length] at hfull
  have hcol : ∀ u < n, ((getRel s 143).testBit u || (getRel s 153).testBit u ||
      (getRel s 161).testBit u) = true := by
    intro u hu
    apply hI.acc u hu
    rw [hfull, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    have : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
    omega
  let col : ℕ → ℕ := fun u =>
    if (getRel s 143).testBit u then 0 else if (getRel s 153).testBit u then 1 else 2
  have k : ∀ x < n, (col x = 0 → (getRel s 143).testBit x = true) ∧
      (col x = 1 → (getRel s 153).testBit x = true) ∧
      (col x = 2 → (getRel s 161).testBit x = true) := by
    intro x hx
    have := hcol x hx
    simp only [col]
    by_cases a : (getRel s 143).testBit x = true <;>
      by_cases b : (getRel s 153).testBit x = true <;> simp_all
  apply threeCol_of_coloring n m col
  · intro i _; simp only [col]; split_ifs <;> omega
  · intro u hu v hv hadj heq
    have h3 : col u < 3 := by simp only [col]; split_ifs <;> omega
    rcases (show col u = 0 ∨ col u = 1 ∨ col u = 2 by omega) with c | c | c
    · exact hI.b143 u v hu hv hadj ⟨(k u hu).1 c, (k v hv).1 (heq ▸ c)⟩
    · exact hI.b153 u v hu hv hadj ⟨(k u hu).2.1 c, (k v hv).2.1 (heq ▸ c)⟩
    · exact hI.b161 u v hu hv hadj ⟨(k u hu).2.2 c, (k v hv).2.2 (heq ▸ c)⟩

end PEqualNP.Outside.L_lib_7484

theorem PEqualNP.Outside.L_lib_7484 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 143, PEqualNP.UniformTemplate.Rule.prev 153, PEqualNP.UniformTemplate.Rule.prev 161, PEqualNP.UniformTemplate.Rule.prev 162, PEqualNP.UniformTemplate.Rule.prev 164, PEqualNP.UniformTemplate.Rule.prev 165, PEqualNP.UniformTemplate.Rule.prev 166, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 1 3, PEqualNP.UniformTemplate.Rule.or 2 3, PEqualNP.UniformTemplate.Rule.or 11 3, PEqualNP.UniformTemplate.Rule.not 14, PEqualNP.UniformTemplate.Rule.and 8 1, PEqualNP.UniformTemplate.Rule.ex 1 16, PEqualNP.UniformTemplate.Rule.and 10 17, PEqualNP.UniformTemplate.Rule.ex 2 18, PEqualNP.UniformTemplate.Rule.and 8 2, PEqualNP.UniformTemplate.Rule.ex 1 20, PEqualNP.UniformTemplate.Rule.and 10 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.and 8 3, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 10 25, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.and 19 23, PEqualNP.UniformTemplate.Rule.and 19 27, PEqualNP.UniformTemplate.Rule.and 23 27, PEqualNP.UniformTemplate.Rule.and 28 27, PEqualNP.UniformTemplate.Rule.and 15 31, PEqualNP.UniformTemplate.Rule.or 28 29, PEqualNP.UniformTemplate.Rule.or 33 30, PEqualNP.UniformTemplate.Rule.and 15 34, PEqualNP.UniformTemplate.Rule.or 19 23, PEqualNP.UniformTemplate.Rule.or 36 27, PEqualNP.UniformTemplate.Rule.and 15 37, PEqualNP.UniformTemplate.Rule.ex 1 32, PEqualNP.UniformTemplate.Rule.ex 1 35, PEqualNP.UniformTemplate.Rule.ex 1 38, PEqualNP.UniformTemplate.Rule.not 39, PEqualNP.UniformTemplate.Rule.and 42 35, PEqualNP.UniformTemplate.Rule.or 32 43, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 45 38, PEqualNP.UniformTemplate.Rule.not 41, PEqualNP.UniformTemplate.Rule.and 47 15, PEqualNP.UniformTemplate.Rule.or 46 48, PEqualNP.UniformTemplate.Rule.or 44 49, PEqualNP.UniformTemplate.Rule.and 8 50, PEqualNP.UniformTemplate.Rule.ex 1 51, PEqualNP.UniformTemplate.Rule.and 52 9, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.not 54, PEqualNP.UniformTemplate.Rule.and 50 56, PEqualNP.UniformTemplate.Rule.and 55 57, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.and 58 59, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 19 61, PEqualNP.UniformTemplate.Rule.and 58 62, PEqualNP.UniformTemplate.Rule.not 27, PEqualNP.UniformTemplate.Rule.and 28 64, PEqualNP.UniformTemplate.Rule.and 58 65, PEqualNP.UniformTemplate.Rule.and 58 31, PEqualNP.UniformTemplate.Rule.ex 1 67, PEqualNP.UniformTemplate.Rule.and 8 67, PEqualNP.UniformTemplate.Rule.ex 1 69, PEqualNP.UniformTemplate.Rule.and 10 70, PEqualNP.UniformTemplate.Rule.ex 2 71, PEqualNP.UniformTemplate.Rule.and 72 1, PEqualNP.UniformTemplate.Rule.and 72 2, PEqualNP.UniformTemplate.Rule.and 72 3, PEqualNP.UniformTemplate.Rule.or 5 73, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 77, PEqualNP.UniformTemplate.Rule.and 10 78, PEqualNP.UniformTemplate.Rule.ex 2 79, PEqualNP.UniformTemplate.Rule.and 11 80, PEqualNP.UniformTemplate.Rule.or 76 81, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 82 83, PEqualNP.UniformTemplate.Rule.ex 1 84, PEqualNP.UniformTemplate.Rule.or 6 73, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 87, PEqualNP.UniformTemplate.Rule.and 10 88, PEqualNP.UniformTemplate.Rule.ex 2 89, PEqualNP.UniformTemplate.Rule.and 12 90, PEqualNP.UniformTemplate.Rule.or 86 91, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.and 92 93, PEqualNP.UniformTemplate.Rule.ex 1 94, PEqualNP.UniformTemplate.Rule.or 7 74, PEqualNP.UniformTemplate.Rule.and 8 7, PEqualNP.UniformTemplate.Rule.ex 1 97, PEqualNP.UniformTemplate.Rule.and 10 98, PEqualNP.UniformTemplate.Rule.ex 2 99, PEqualNP.UniformTemplate.Rule.and 13 100, PEqualNP.UniformTemplate.Rule.or 96 101, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.and 102 103, PEqualNP.UniformTemplate.Rule.ex 1 104, PEqualNP.UniformTemplate.Rule.or 85 95, PEqualNP.UniformTemplate.Rule.or 106 105, PEqualNP.UniformTemplate.Rule.not 107, PEqualNP.UniformTemplate.Rule.and 68 108, PEqualNP.UniformTemplate.Rule.and 5 74, PEqualNP.UniformTemplate.Rule.ex 1 110, PEqualNP.UniformTemplate.Rule.not 111, PEqualNP.UniformTemplate.Rule.and 109 112, PEqualNP.UniformTemplate.Rule.not 113, PEqualNP.UniformTemplate.Rule.and 109 114, PEqualNP.UniformTemplate.Rule.and 6 75, PEqualNP.UniformTemplate.Rule.ex 1 116, PEqualNP.UniformTemplate.Rule.not 117, PEqualNP.UniformTemplate.Rule.and 115 118, PEqualNP.UniformTemplate.Rule.not 119, PEqualNP.UniformTemplate.Rule.and 114 120, PEqualNP.UniformTemplate.Rule.and 109 121, PEqualNP.UniformTemplate.Rule.and 7 75, PEqualNP.UniformTemplate.Rule.ex 1 123, PEqualNP.UniformTemplate.Rule.not 124, PEqualNP.UniformTemplate.Rule.and 122 125, PEqualNP.UniformTemplate.Rule.not 126, PEqualNP.UniformTemplate.Rule.and 121 127, PEqualNP.UniformTemplate.Rule.and 109 128, PEqualNP.UniformTemplate.Rule.and 113 5, PEqualNP.UniformTemplate.Rule.and 119 6, PEqualNP.UniformTemplate.Rule.and 126 7, PEqualNP.UniformTemplate.Rule.or 130 131, PEqualNP.UniformTemplate.Rule.not 133, PEqualNP.UniformTemplate.Rule.and 1 134, PEqualNP.UniformTemplate.Rule.and 2 130, PEqualNP.UniformTemplate.Rule.or 135 136, PEqualNP.UniformTemplate.Rule.and 3 131, PEqualNP.UniformTemplate.Rule.or 137 138, PEqualNP.UniformTemplate.Rule.or 113 119, PEqualNP.UniformTemplate.Rule.and 140 67, PEqualNP.UniformTemplate.Rule.or 60 141, PEqualNP.UniformTemplate.Rule.or 139 142, PEqualNP.UniformTemplate.Rule.or 130 132, PEqualNP.UniformTemplate.Rule.not 144, PEqualNP.UniformTemplate.Rule.and 2 145, PEqualNP.UniformTemplate.Rule.and 1 130, PEqualNP.UniformTemplate.Rule.or 146 147, PEqualNP.UniformTemplate.Rule.and 3 132, PEqualNP.UniformTemplate.Rule.or 148 149, PEqualNP.UniformTemplate.Rule.and 126 67, PEqualNP.UniformTemplate.Rule.or 63 151, PEqualNP.UniformTemplate.Rule.or 150 152, PEqualNP.UniformTemplate.Rule.or 131 132, PEqualNP.UniformTemplate.Rule.not 154, PEqualNP.UniformTemplate.Rule.and 3 155, PEqualNP.UniformTemplate.Rule.and 1 131, PEqualNP.UniformTemplate.Rule.or 156 157, PEqualNP.UniformTemplate.Rule.and 2 132, PEqualNP.UniformTemplate.Rule.or 158 159, PEqualNP.UniformTemplate.Rule.or 160 66, PEqualNP.UniformTemplate.Rule.or 4 129, PEqualNP.UniformTemplate.Rule.and 68 107, PEqualNP.UniformTemplate.Rule.and 163 82, PEqualNP.UniformTemplate.Rule.and 163 92, PEqualNP.UniformTemplate.Rule.and 163 102, PEqualNP.UniformTemplate.Rule.not 162, PEqualNP.UniformTemplate.Rule.or 143 153, PEqualNP.UniformTemplate.Rule.or 168 161, PEqualNP.UniformTemplate.Rule.and 167 169]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    PEqualNP.UniformTemplate.answer n 2 m T = true →
    PEqualNP.UniformTemplate.threeCol n m = true)) := by
  exact ⟨PEqualNP.Outside.L_lib_7484.wf,
    fun n m hn h => PEqualNP.Outside.L_lib_7484.main n m hn h⟩
