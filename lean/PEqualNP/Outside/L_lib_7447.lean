import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7447_aux

open PEqualNP.UniformTemplate

def T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 50, PEqualNP.UniformTemplate.Rule.prev 51, PEqualNP.UniformTemplate.Rule.prev 52, PEqualNP.UniformTemplate.Rule.prev 56, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 7 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 19 8, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 21, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 6 2, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 6 3, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.and 27 9, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.and 23 29, PEqualNP.UniformTemplate.Rule.and 21 5, PEqualNP.UniformTemplate.Rule.or 2 31, PEqualNP.UniformTemplate.Rule.or 32 30, PEqualNP.UniformTemplate.Rule.and 25 9, PEqualNP.UniformTemplate.Rule.ex 3 34, PEqualNP.UniformTemplate.Rule.and 23 35, PEqualNP.UniformTemplate.Rule.and 21 23, PEqualNP.UniformTemplate.Rule.and 37 8, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 39 36, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 33 41, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 40 43, PEqualNP.UniformTemplate.Rule.or 42 44, PEqualNP.UniformTemplate.Rule.ex 2 45, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.not 47, PEqualNP.UniformTemplate.Rule.and 17 48, PEqualNP.UniformTemplate.Rule.or 1 49, PEqualNP.UniformTemplate.Rule.and 33 47, PEqualNP.UniformTemplate.Rule.and 40 47, PEqualNP.UniformTemplate.Rule.and 5 40, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.ex 1 54, PEqualNP.UniformTemplate.Rule.or 4 55, PEqualNP.UniformTemplate.Rule.not 56]

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem maskOf_congr (N : Nat) (p q : Nat → Bool) (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N
  · rw [h t ht]
  · simp [ht]

theorem maskOf_and (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  generalize q t = c
  cases a <;> cases b <;> cases c <;> rfl

theorem maskOf_or (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  generalize q t = c
  cases a <;> cases b <;> cases c <;> rfl

theorem maskOf_not (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  cases a <;> cases b <;> rfl

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    (maskOf N p == 2 ^ N - 1) = true ↔ ∀ t, t < N → p t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    have h1 : (maskOf N p).testBit t = (2 ^ N - 1).testBit t := by rw [h]
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one] at h1
    simpa [ht] using h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]


theorem any_range_congr (n : Nat) (f g : Nat → Bool) (h : ∀ v, v < n → f v = g v) :
    (List.range n).any f = (List.range n).any g := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hf⟩
    exact ⟨v, hv, by rw [← h v (List.mem_range.mp hv)]; exact hf⟩
  · rintro ⟨v, hv, hf⟩
    exact ⟨v, hv, by rw [h v (List.mem_range.mp hv)]; exact hf⟩

def M (n : Nat) (Q : Nat → Nat → Nat → Bool) : Nat :=
  maskOf (n ^ 3) (fun t => Q (dig n t 1) (dig n t 2) (dig n t 3))

def enc (n a b c : Nat) : Nat := a + n * (b + n * c)

theorem dig_1 (n t : Nat) : dig n t 1 = t % n := by simp [dig]

theorem dig_2 (n t : Nat) : dig n t 2 = t / n % n := by simp [dig]

theorem dig_3 (n t : Nat) : dig n t 3 = t / n / n % n := by
  simp [dig, Nat.div_div_eq_div_mul, pow_two]

theorem dig_lt (n t a : Nat) (hn : 0 < n) : dig n t a < n := Nat.mod_lt _ hn

theorem enc_div (n a X : Nat) (ha : a < n) : (a + n * X) / n = X := by
  have hn : 0 < n := by omega
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem enc_d1 (n a b c : Nat) (ha : a < n) : dig n (enc n a b c) 1 = a := by
  rw [dig_1]
  unfold enc
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt ha

theorem enc_d2 (n a b c : Nat) (ha : a < n) (hb : b < n) : dig n (enc n a b c) 2 = b := by
  rw [dig_2]
  unfold enc
  rw [enc_div n a _ ha, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hb

theorem enc_d3 (n a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n) : dig n (enc n a b c) 3 = c := by
  rw [dig_3]
  unfold enc
  rw [enc_div n a _ ha, enc_div n b _ hb]
  exact Nat.mod_eq_of_lt hc

theorem enc_lt (n a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n) : enc n a b c < n ^ 3 := by
  unfold enc
  have h1 : b + n * c + 1 ≤ n * n := by nlinarith
  have h2 := Nat.mul_le_mul_left n h1
  have h3 : n ^ 3 = n * (n * n) := by ring
  rw [h3]
  nlinarith

theorem enc_surj (n t : Nat) (ht : t < n ^ 3) :
    t = enc n (dig n t 1) (dig n t 2) (dig n t 3) := by
  rw [dig_1, dig_2, dig_3]
  unfold enc
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at ht
    · exact h
  have h3 : t / n / n < n := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_lt_of_lt_mul
    calc t < n ^ 3 := ht
      _ = n * n * n := by ring
  rw [Nat.mod_eq_of_lt h3]
  have e1 := Nat.mod_add_div t n
  have e2 := Nat.mod_add_div (t / n) n
  rw [e2]
  exact e1.symm

theorem setDig_1 (n a b c v : Nat) (ha : a < n) : setDig n (enc n a b c) 1 v = enc n v b c := by
  unfold setDig
  rw [enc_d1 n a b c ha]
  unfold enc
  simp only [Nat.sub_self, pow_zero, Nat.mul_one]
  omega

theorem setDig_2 (n a b c v : Nat) (ha : a < n) (hb : b < n) : setDig n (enc n a b c) 2 v = enc n a v c := by
  unfold setDig
  rw [enc_d2 n a b c ha hb]
  unfold enc
  simp only [show 2 - 1 = 1 from rfl, pow_one]
  have e : a + n * (b + n * c) = (a + n * (n * c)) + b * n := by ring
  rw [e, Nat.add_sub_cancel]
  ring

theorem setDig_3 (n a b c v : Nat) (ha : a < n) (hb : b < n) (hc : c < n) :
    setDig n (enc n a b c) 3 v = enc n a b v := by
  unfold setDig
  rw [enc_d3 n a b c ha hb hc]
  unfold enc
  simp only [show 3 - 1 = 2 from rfl]
  have e : a + n * (b + n * c) = (a + n * b) + c * n ^ 2 := by ring
  rw [e, Nat.add_sub_cancel]
  ring

theorem pos_of_lt (n t : Nat) (ht : t < n ^ 3) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp at ht
  · exact h

theorem M_congr (n : Nat) (Q Q' : Nat → Nat → Nat → Bool)
    (h : ∀ x y z, x < n → y < n → z < n → Q x y z = Q' x y z) : M n Q = M n Q' := by
  unfold M
  apply maskOf_congr
  intro t ht
  have hn := pos_of_lt n t ht
  exact h _ _ _ (dig_lt _ _ _ hn) (dig_lt _ _ _ hn) (dig_lt _ _ _ hn)

theorem M_and (n : Nat) (Q1 Q2 : Nat → Nat → Nat → Bool) :
    M n Q1 &&& M n Q2 = M n (fun x y z => Q1 x y z && Q2 x y z) := maskOf_and _ _ _

theorem M_or (n : Nat) (Q1 Q2 : Nat → Nat → Nat → Bool) :
    M n Q1 ||| M n Q2 = M n (fun x y z => Q1 x y z || Q2 x y z) := maskOf_or _ _ _

theorem M_not (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    (2 ^ (n ^ 3) - 1) ^^^ M n Q = M n (fun x y z => !Q x y z) := maskOf_not _ _

theorem M_ex1 (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (M n Q) (setDig n t 1 v)) =
    M n (fun _ y z => (List.range n).any fun v => Q v y z) := by
  unfold M
  apply maskOf_congr
  intro t ht
  have hn := pos_of_lt n t ht
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ : ∃ a b c, a < n ∧ b < n ∧ c < n ∧ t = enc n a b c :=
    ⟨_, _, _, dig_lt _ _ _ hn, dig_lt _ _ _ hn, dig_lt _ _ _ hn, enc_surj n t ht⟩
  dsimp only
  rw [enc_d2 n a b c ha hb, enc_d3 n a b c ha hb hc]
  apply any_range_congr
  intro v hv
  rw [setDig_1 n a b c v ha, testBit_maskOf, enc_d1 n v b c hv, enc_d2 n v b c hv hb,
    enc_d3 n v b c hv hb hc]
  simp [enc_lt n v b c hv hb hc]

theorem M_ex2 (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (M n Q) (setDig n t 2 v)) =
    M n (fun x _ z => (List.range n).any fun v => Q x v z) := by
  unfold M
  apply maskOf_congr
  intro t ht
  have hn := pos_of_lt n t ht
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ : ∃ a b c, a < n ∧ b < n ∧ c < n ∧ t = enc n a b c :=
    ⟨_, _, _, dig_lt _ _ _ hn, dig_lt _ _ _ hn, dig_lt _ _ _ hn, enc_surj n t ht⟩
  dsimp only
  rw [enc_d1 n a b c ha, enc_d3 n a b c ha hb hc]
  apply any_range_congr
  intro v hv
  rw [setDig_2 n a b c v ha hb, testBit_maskOf, enc_d1 n a v c ha, enc_d2 n a v c ha hv,
    enc_d3 n a v c ha hv hc]
  simp [enc_lt n a v c ha hv hc]

theorem M_ex3 (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (M n Q) (setDig n t 3 v)) =
    M n (fun x y _ => (List.range n).any fun v => Q x y v) := by
  unfold M
  apply maskOf_congr
  intro t ht
  have hn := pos_of_lt n t ht
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ : ∃ a b c, a < n ∧ b < n ∧ c < n ∧ t = enc n a b c :=
    ⟨_, _, _, dig_lt _ _ _ hn, dig_lt _ _ _ hn, dig_lt _ _ _ hn, enc_surj n t ht⟩
  dsimp only
  rw [enc_d1 n a b c ha, enc_d2 n a b c ha hb]
  apply any_range_congr
  intro v hv
  rw [setDig_3 n a b c v ha hb hc, testBit_maskOf, enc_d1 n a b v ha, enc_d2 n a b v ha hb,
    enc_d3 n a b v ha hb hv]
  simp [enc_lt n a b v ha hb hv]

theorem ev_and (n r m : Nat) (prv cur : List Nat) (i k : Nat) :
    evalRule n r m prv cur (.and i k) = getRel cur i &&& getRel cur k := rfl

theorem ev_or (n r m : Nat) (prv cur : List Nat) (i k : Nat) :
    evalRule n r m prv cur (.or i k) = getRel cur i ||| getRel cur k := rfl

theorem ev_not (n r m : Nat) (prv cur : List Nat) (i : Nat) :
    evalRule n r m prv cur (.not i) = (2 ^ (n ^ r) - 1) ^^^ getRel cur i := rfl

theorem ev_prev (n r m : Nat) (prv cur : List Nat) (i : Nat) :
    evalRule n r m prv cur (.prev i) = getRel prv i := rfl

theorem ev_ex1 (n m : Nat) (prv cur : List Nat) (i : Nat) (Q : Nat → Nat → Nat → Bool)
    (h : getRel cur i = M n Q) :
    evalRule n 3 m prv cur (.ex 1 i) = M n (fun _ y z => (List.range n).any fun v => Q v y z) := by
  show maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (getRel cur i) (setDig n t 1 v)) = _
  rw [h]
  exact M_ex1 n Q

theorem ev_ex2 (n m : Nat) (prv cur : List Nat) (i : Nat) (Q : Nat → Nat → Nat → Bool)
    (h : getRel cur i = M n Q) :
    evalRule n 3 m prv cur (.ex 2 i) = M n (fun x _ z => (List.range n).any fun v => Q x v z) := by
  show maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (getRel cur i) (setDig n t 2 v)) = _
  rw [h]
  exact M_ex2 n Q

theorem ev_ex3 (n m : Nat) (prv cur : List Nat) (i : Nat) (Q : Nat → Nat → Nat → Bool)
    (h : getRel cur i = M n Q) :
    evalRule n 3 m prv cur (.ex 3 i) = M n (fun x y _ => (List.range n).any fun v => Q x y v) := by
  show maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (getRel cur i) (setDig n t 3 v)) = _
  rw [h]
  exact M_ex3 n Q

def run (n r m : Nat) (prv : List Nat) (rs : List Rule) (cur : List Nat) : List Nat :=
  rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur

theorem run_append (n r m : Nat) (prv : List Nat) (A B : List Rule) (cur : List Nat) :
    run n r m prv (A ++ B) cur = run n r m prv B (run n r m prv A cur) := by
  unfold run
  rw [List.foldl_append]

theorem run_one (n r m : Nat) (prv : List Nat) (rl : Rule) (cur : List Nat) :
    run n r m prv [rl] cur = cur ++ [evalRule n r m prv cur rl] := rfl

theorem run_length (n r m : Nat) (prv : List Nat) : ∀ (rs : List Rule) (cur : List Nat),
    (run n r m prv rs cur).length = cur.length + rs.length := by
  intro rs
  induction rs with
  | nil => intro cur; rfl
  | cons x rest ih =>
    intro cur
    show (run n r m prv rest (cur ++ [evalRule n r m prv cur x])).length = _
    rw [ih]
    simp
    omega

theorem getRel_keep (cur : List Nat) (x i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ cur.length) :
    getRel (cur ++ [x]) i = getRel cur i := by
  unfold getRel
  rw [List.getD_append _ _ _ _ (by omega)]

theorem getRel_last (cur : List Nat) (x i : Nat) (h : i = cur.length + 1) :
    getRel (cur ++ [x]) i = x := by
  subst h
  unfold getRel
  simp

theorem run_keep (n r m : Nat) (prv : List Nat) : ∀ (rs : List Rule) (cur : List Nat) (i : Nat),
    1 ≤ i → i ≤ cur.length → getRel (run n r m prv rs cur) i = getRel cur i := by
  intro rs
  induction rs with
  | nil => intro cur i _ _; rfl
  | cons x rest ih =>
    intro cur i h1 h2
    show getRel (run n r m prv rest (cur ++ [evalRule n r m prv cur x])) i = _
    rw [ih _ i h1 (by simp; omega), getRel_keep _ _ _ h1 h2]


def refOK (j : Nat) : Rule → Bool
  | .and i k => decide (1 ≤ i ∧ i ≤ j ∧ 1 ≤ k ∧ k ≤ j)
  | .or i k => decide (1 ≤ i ∧ i ≤ j ∧ 1 ≤ k ∧ k ≤ j)
  | .not i => decide (1 ≤ i ∧ i ≤ j)
  | .ex _ i => decide (1 ≤ i ∧ i ≤ j)
  | _ => true

theorem eval_congr (n r m : Nat) (prv cur cur' : List Nat) (j : Nat) (rl : Rule)
    (h : ∀ i, 1 ≤ i → i ≤ j → getRel cur i = getRel cur' i) (hr : refOK j rl = true) :
    evalRule n r m prv cur rl = evalRule n r m prv cur' rl := by
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and i k =>
    simp only [refOK, decide_eq_true_eq] at hr
    show getRel cur i &&& getRel cur k = getRel cur' i &&& getRel cur' k
    rw [h i hr.1 hr.2.1, h k hr.2.2.1 hr.2.2.2]
  | or i k =>
    simp only [refOK, decide_eq_true_eq] at hr
    show getRel cur i ||| getRel cur k = getRel cur' i ||| getRel cur' k
    rw [h i hr.1 hr.2.1, h k hr.2.2.1 hr.2.2.2]
  | not i =>
    simp only [refOK, decide_eq_true_eq] at hr
    show (2 ^ (n ^ r) - 1) ^^^ getRel cur i = (2 ^ (n ^ r) - 1) ^^^ getRel cur' i
    rw [h i hr.1 hr.2]
  | ex a i =>
    simp only [refOK, decide_eq_true_eq] at hr
    show maskOf (n ^ r) (fun t => (List.range n).any fun v => Nat.testBit (getRel cur i) (setDig n t a v)) =
      maskOf (n ^ r) (fun t => (List.range n).any fun v => Nat.testBit (getRel cur' i) (setDig n t a v))
    rw [h i hr.1 hr.2]
  | prev i => rfl

theorem round_eq (n m : Nat) (prv : List Nat) (rs : List Rule) (i : Nat) (rl : Rule)
    (hi : rs[i]? = some rl) (hr : refOK i rl = true) :
    getRel (PEqualNP.UniformTemplate.round n 3 m rs prv) (i + 1) =
      evalRule n 3 m prv (PEqualNP.UniformTemplate.round n 3 m rs prv) rl := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  have hlenC : (run n 3 m prv (rs.take i) []).length = i := by
    rw [run_length]
    simp
    omega
  have hR : PEqualNP.UniformTemplate.round n 3 m rs prv = run n 3 m prv (rs.drop (i + 1))
      (run n 3 m prv (rs.take i) [] ++ [evalRule n 3 m prv (run n 3 m prv (rs.take i) []) rl]) := by
    show run n 3 m prv rs [] = _
    conv_lhs => rw [← List.take_append_drop i rs, List.drop_eq_getElem_cons hlt, hget]
    rw [run_append, ← List.singleton_append, run_append, run_one]
  have hk : ∀ j, 1 ≤ j → j ≤ i + 1 → getRel (PEqualNP.UniformTemplate.round n 3 m rs prv) j =
      getRel (run n 3 m prv (rs.take i) [] ++ [evalRule n 3 m prv (run n 3 m prv (rs.take i) []) rl]) j := by
    intro j h1 h2
    rw [hR]
    exact run_keep _ _ _ _ _ _ j h1 (by simp; omega)
  rw [hk (i + 1) (by omega) le_rfl, getRel_last _ _ _ (by omega)]
  apply eval_congr n 3 m prv _ _ i rl _ hr
  intro j h1 h2
  rw [hk j h1 (by omega), getRel_keep _ _ _ h1 (by omega)]

theorem any_sel (n y : Nat) (f : Nat → Bool) (hy : y < n) :
    (List.range n).any (fun v => (v == y) && f v) = f y := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨v, _, h⟩
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact h
  · intro h
    exact ⟨y, List.mem_range.mpr hy, by rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨rfl, h⟩⟩

theorem any_sel' (n x : Nat) (f : Nat → Bool) (hx : x < n) :
    (List.range n).any (fun v => (x == v) && f v) = f x := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨v, _, h⟩
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact h
  · intro h
    exact ⟨x, List.mem_range.mpr hx, by rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨rfl, h⟩⟩

theorem any_lt (n x p : Nat) (hx : x < n) :
    (List.range n).any (fun v => decide (v < x) && !decide (v < p)) = decide (p < x) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨v, _, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  · intro h
    refine ⟨p, List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

theorem any_eqp (n p : Nat) (f : Nat → Bool) :
    (List.range n).any (fun v => (!decide (v < p) && !decide (p < v)) && f v) = (decide (p < n) && f p) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    have hv' := List.mem_range.mp hv
    have e : v = p := by omega
    subst e
    exact ⟨hv', h.2⟩
  · intro h
    refine ⟨p, List.mem_range.mpr h.1, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨⟨by omega, by omega⟩, h.2⟩

def nb (n m p x : Nat) : Bool := decide (p < n) && adj m x p

def oz (n m : Nat) (R : Nat → Nat → Bool) (x y : Nat) : Bool := (List.range n).any fun v => R x v && adj m v y

def S1 (n m p : Nat) (S O : Nat → Nat → Bool) (x y : Nat) : Bool :=
  (S x y || (nb n m p x && (x == y))) || (nb n m p y && oz n m O x y)

def O1 (n m p : Nat) (S O : Nat → Nat → Bool) (x y : Nat) : Bool :=
  (O x y || ((nb n m p x && nb n m p y) && adj m x y)) || (nb n m p y && oz n m S x y)

def chg (n m p : Nat) (S O : Nat → Nat → Bool) : Bool :=
  (List.range n).any fun u => (List.range n).any fun v =>
    (S1 n m p S O u v && !S u v) || (O1 n m p S O u v && !O u v)

def dd (n m p : Nat) (S O : Nat → Nat → Bool) : Bool := (List.range n).any fun u => O1 n m p S O u u

theorem p50 (x p : Nat) (c : Bool) :
    (decide (x < p) || ((!decide (x < p) && !decide (p < x)) && !c)) = decide (x < (if c then p else p + 1)) := by
  cases c <;> by_cases h1 : x < p <;> by_cases h2 : p < x <;> simp [h1, h2] <;> omega

set_option maxHeartbeats 4000000 in
theorem step_ok (n m : Nat) (prv : List Nat) (p : Nat) (S O : Nat → Nat → Bool) (D : Bool)
    (h50 : getRel prv 50 = M n (fun x _ _ => decide (x < p)))
    (h51 : getRel prv 51 = M n (fun x y _ => S x y))
    (h52 : getRel prv 52 = M n (fun x y _ => O x y))
    (h56 : getRel prv 56 = M n (fun _ _ _ => D)) :
    getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 50 = M n (fun x _ _ => decide (x < (if chg n m p S O then p else p + 1))) ∧
    getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 51 = M n (fun x y _ => S1 n m p S O x y && chg n m p S O) ∧
    getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 52 = M n (fun x y _ => O1 n m p S O x y && chg n m p S O) ∧
    getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 56 = M n (fun _ _ _ => D || dd n m p S O) ∧
    getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 57 = M n (fun _ _ _ => !(D || dd n m p S O)) := by
  have r1 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 1 = M n (fun x _ _ => decide (x < p)) := by
    rw [round_eq n m prv T 0 _ rfl (by decide), ev_prev]
    exact h50
  have r2 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 2 = M n (fun x y _ => S x y) := by
    rw [round_eq n m prv T 1 _ rfl (by decide), ev_prev]
    exact h51
  have r3 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 3 = M n (fun x y _ => O x y) := by
    rw [round_eq n m prv T 2 _ rfl (by decide), ev_prev]
    exact h52
  have r4 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 4 = M n (fun _ _ _ => D) := by
    rw [round_eq n m prv T 3 _ rfl (by decide), ev_prev]
    exact h56
  have r5 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 5 = M n (fun x y _ => x == y) := by
    rw [round_eq n m prv T 4 _ rfl (by decide)]
    rfl
  have r6 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 6 = M n (fun _ y z => y == z) := by
    rw [round_eq n m prv T 5 _ rfl (by decide)]
    rfl
  have r7 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 7 = M n (fun x y _ => decide (y < x)) := by
    rw [round_eq n m prv T 6 _ rfl (by decide)]
    rfl
  have r8 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 8 = M n (fun x y _ => adj m x y) := by
    rw [round_eq n m prv T 7 _ rfl (by decide)]
    rfl
  have r9 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 9 = M n (fun _ y z => adj m z y) := by
    rw [round_eq n m prv T 8 _ rfl (by decide)]
    rfl
  have r10 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 10 = M n (fun x y _ => (x == y) && decide (x < p)) := by
    rw [round_eq n m prv T 9 _ rfl (by decide), ev_and, r5, r1, M_and] <;> rfl
  have r11 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 11 = M n (fun _ y _ => decide (y < p)) := by
    rw [round_eq n m prv T 10 _ rfl (by decide), ev_ex1 n m prv _ 10 _ r10]
    apply M_congr
    intro x y z hx hy hz
    exact any_sel n y (fun v => decide (v < p)) hy
  have r12 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 12 = M n (fun x _ _ => !decide (x < p)) := by
    rw [round_eq n m prv T 11 _ rfl (by decide), ev_not, r1, M_not] <;> rfl
  have r13 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 13 = M n (fun _ y _ => !decide (y < p)) := by
    rw [round_eq n m prv T 12 _ rfl (by decide), ev_not, r11, M_not] <;> rfl
  have r14 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 14 = M n (fun x y _ => decide (y < x) && !decide (y < p)) := by
    rw [round_eq n m prv T 13 _ rfl (by decide), ev_and, r7, r13, M_and] <;> rfl
  have r15 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 15 = M n (fun x _ _ => decide (p < x)) := by
    rw [round_eq n m prv T 14 _ rfl (by decide), ev_ex2 n m prv _ 14 _ r14]
    apply M_congr
    intro x y z hx hy hz
    exact any_lt n x p hx
  have r16 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 16 = M n (fun x _ _ => !decide (p < x)) := by
    rw [round_eq n m prv T 15 _ rfl (by decide), ev_not, r15, M_not] <;> rfl
  have r17 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 17 = M n (fun x _ _ => !decide (x < p) && !decide (p < x)) := by
    rw [round_eq n m prv T 16 _ rfl (by decide), ev_and, r12, r16, M_and] <;> rfl
  have r18 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 18 = M n (fun x y _ => (x == y) && (!decide (x < p) && !decide (p < x))) := by
    rw [round_eq n m prv T 17 _ rfl (by decide), ev_and, r5, r17, M_and] <;> rfl
  have r19 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 19 = M n (fun _ y _ => !decide (y < p) && !decide (p < y)) := by
    rw [round_eq n m prv T 18 _ rfl (by decide), ev_ex1 n m prv _ 18 _ r18]
    apply M_congr
    intro x y z hx hy hz
    exact any_sel n y (fun v => !decide (v < p) && !decide (p < v)) hy
  have r20 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 20 = M n (fun x y _ => (!decide (y < p) && !decide (p < y)) && adj m x y) := by
    rw [round_eq n m prv T 19 _ rfl (by decide), ev_and, r19, r8, M_and] <;> rfl
  have r21 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 21 = M n (fun x _ _ => nb n m p x) := by
    rw [round_eq n m prv T 20 _ rfl (by decide), ev_ex2 n m prv _ 20 _ r20]
    apply M_congr
    intro x y z hx hy hz
    exact any_eqp n p (fun v => adj m x v)
  have r22 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 22 = M n (fun x y _ => (x == y) && nb n m p x) := by
    rw [round_eq n m prv T 21 _ rfl (by decide), ev_and, r5, r21, M_and] <;> rfl
  have r23 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 23 = M n (fun _ y _ => nb n m p y) := by
    rw [round_eq n m prv T 22 _ rfl (by decide), ev_ex1 n m prv _ 22 _ r22]
    apply M_congr
    intro x y z hx hy hz
    exact any_sel n y (fun v => nb n m p v) hy
  have r24 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 24 = M n (fun x y z => (y == z) && S x y) := by
    rw [round_eq n m prv T 23 _ rfl (by decide), ev_and, r6, r2, M_and] <;> rfl
  have r25 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 25 = M n (fun x _ z => S x z) := by
    rw [round_eq n m prv T 24 _ rfl (by decide), ev_ex2 n m prv _ 24 _ r24]
    apply M_congr
    intro x y z hx hy hz
    exact any_sel n z (fun v => S x v) hz
  have r26 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 26 = M n (fun x y z => (y == z) && O x y) := by
    rw [round_eq n m prv T 25 _ rfl (by decide), ev_and, r6, r3, M_and] <;> rfl
  have r27 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 27 = M n (fun x _ z => O x z) := by
    rw [round_eq n m prv T 26 _ rfl (by decide), ev_ex2 n m prv _ 26 _ r26]
    apply M_congr
    intro x y z hx hy hz
    exact any_sel n z (fun v => O x v) hz
  have r28 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 28 = M n (fun x y z => O x z && adj m z y) := by
    rw [round_eq n m prv T 27 _ rfl (by decide), ev_and, r27, r9, M_and] <;> rfl
  have r29 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 29 = M n (fun x y _ => oz n m O x y) := by
    rw [round_eq n m prv T 28 _ rfl (by decide), ev_ex3 n m prv _ 28 _ r28] <;> rfl
  have r30 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 30 = M n (fun x y _ => nb n m p y && oz n m O x y) := by
    rw [round_eq n m prv T 29 _ rfl (by decide), ev_and, r23, r29, M_and] <;> rfl
  have r31 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 31 = M n (fun x y _ => nb n m p x && (x == y)) := by
    rw [round_eq n m prv T 30 _ rfl (by decide), ev_and, r21, r5, M_and] <;> rfl
  have r32 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 32 = M n (fun x y _ => S x y || (nb n m p x && (x == y))) := by
    rw [round_eq n m prv T 31 _ rfl (by decide), ev_or, r2, r31, M_or] <;> rfl
  have r33 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 33 = M n (fun x y _ => S1 n m p S O x y) := by
    rw [round_eq n m prv T 32 _ rfl (by decide), ev_or, r32, r30, M_or] <;> rfl
  have r34 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 34 = M n (fun x y z => S x z && adj m z y) := by
    rw [round_eq n m prv T 33 _ rfl (by decide), ev_and, r25, r9, M_and] <;> rfl
  have r35 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 35 = M n (fun x y _ => oz n m S x y) := by
    rw [round_eq n m prv T 34 _ rfl (by decide), ev_ex3 n m prv _ 34 _ r34] <;> rfl
  have r36 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 36 = M n (fun x y _ => nb n m p y && oz n m S x y) := by
    rw [round_eq n m prv T 35 _ rfl (by decide), ev_and, r23, r35, M_and] <;> rfl
  have r37 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 37 = M n (fun x y _ => nb n m p x && nb n m p y) := by
    rw [round_eq n m prv T 36 _ rfl (by decide), ev_and, r21, r23, M_and] <;> rfl
  have r38 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 38 = M n (fun x y _ => (nb n m p x && nb n m p y) && adj m x y) := by
    rw [round_eq n m prv T 37 _ rfl (by decide), ev_and, r37, r8, M_and] <;> rfl
  have r39 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 39 = M n (fun x y _ => O x y || ((nb n m p x && nb n m p y) && adj m x y)) := by
    rw [round_eq n m prv T 38 _ rfl (by decide), ev_or, r3, r38, M_or] <;> rfl
  have r40 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 40 = M n (fun x y _ => O1 n m p S O x y) := by
    rw [round_eq n m prv T 39 _ rfl (by decide), ev_or, r39, r36, M_or] <;> rfl
  have r41 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 41 = M n (fun x y _ => !S x y) := by
    rw [round_eq n m prv T 40 _ rfl (by decide), ev_not, r2, M_not] <;> rfl
  have r42 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 42 = M n (fun x y _ => S1 n m p S O x y && !S x y) := by
    rw [round_eq n m prv T 41 _ rfl (by decide), ev_and, r33, r41, M_and] <;> rfl
  have r43 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 43 = M n (fun x y _ => !O x y) := by
    rw [round_eq n m prv T 42 _ rfl (by decide), ev_not, r3, M_not] <;> rfl
  have r44 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 44 = M n (fun x y _ => O1 n m p S O x y && !O x y) := by
    rw [round_eq n m prv T 43 _ rfl (by decide), ev_and, r40, r43, M_and] <;> rfl
  have r45 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 45 = M n (fun x y _ => (S1 n m p S O x y && !S x y) || (O1 n m p S O x y && !O x y)) := by
    rw [round_eq n m prv T 44 _ rfl (by decide), ev_or, r42, r44, M_or] <;> rfl
  have r46 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 46 = M n (fun x _ _ => (List.range n).any fun v => (S1 n m p S O x v && !S x v) || (O1 n m p S O x v && !O x v)) := by
    rw [round_eq n m prv T 45 _ rfl (by decide), ev_ex2 n m prv _ 45 _ r45] <;> rfl
  have r47 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 47 = M n (fun _ _ _ => chg n m p S O) := by
    rw [round_eq n m prv T 46 _ rfl (by decide), ev_ex1 n m prv _ 46 _ r46] <;> rfl
  have r48 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 48 = M n (fun _ _ _ => !chg n m p S O) := by
    rw [round_eq n m prv T 47 _ rfl (by decide), ev_not, r47, M_not] <;> rfl
  have r49 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 49 = M n (fun x _ _ => (!decide (x < p) && !decide (p < x)) && !chg n m p S O) := by
    rw [round_eq n m prv T 48 _ rfl (by decide), ev_and, r17, r48, M_and] <;> rfl
  have r50 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 50 = M n (fun x _ _ => decide (x < p) || ((!decide (x < p) && !decide (p < x)) && !chg n m p S O)) := by
    rw [round_eq n m prv T 49 _ rfl (by decide), ev_or, r1, r49, M_or] <;> rfl
  have r51 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 51 = M n (fun x y _ => S1 n m p S O x y && chg n m p S O) := by
    rw [round_eq n m prv T 50 _ rfl (by decide), ev_and, r33, r47, M_and] <;> rfl
  have r52 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 52 = M n (fun x y _ => O1 n m p S O x y && chg n m p S O) := by
    rw [round_eq n m prv T 51 _ rfl (by decide), ev_and, r40, r47, M_and] <;> rfl
  have r53 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 53 = M n (fun x y _ => (x == y) && O1 n m p S O x y) := by
    rw [round_eq n m prv T 52 _ rfl (by decide), ev_and, r5, r40, M_and] <;> rfl
  have r54 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 54 = M n (fun x _ _ => O1 n m p S O x x) := by
    rw [round_eq n m prv T 53 _ rfl (by decide), ev_ex2 n m prv _ 53 _ r53]
    apply M_congr
    intro x y z hx hy hz
    exact any_sel' n x (fun v => O1 n m p S O x v) hx
  have r55 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 55 = M n (fun _ _ _ => dd n m p S O) := by
    rw [round_eq n m prv T 54 _ rfl (by decide), ev_ex1 n m prv _ 54 _ r54] <;> rfl
  have r56 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 56 = M n (fun _ _ _ => D || dd n m p S O) := by
    rw [round_eq n m prv T 55 _ rfl (by decide), ev_or, r4, r55, M_or] <;> rfl
  have r57 : getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 57 = M n (fun _ _ _ => !(D || dd n m p S O)) := by
    rw [round_eq n m prv T 56 _ rfl (by decide), ev_not, r56, M_not] <;> rfl
  refine ⟨?_, r51, r52, r56, r57⟩
  rw [r50]
  apply M_congr
  intro x y z hx hy hz
  exact p50 x p _

structure St where
  p : Nat
  S : Nat → Nat → Bool
  O : Nat → Nat → Bool
  D : Bool

def stepA (n m : Nat) (s : St) : St :=
  ⟨if chg n m s.p s.S s.O then s.p else s.p + 1,
   fun x y => S1 n m s.p s.S s.O x y && chg n m s.p s.S s.O,
   fun x y => O1 n m s.p s.S s.O x y && chg n m s.p s.S s.O,
   s.D || dd n m s.p s.S s.O⟩

def st0 : St := ⟨0, fun _ _ => false, fun _ _ => false, false⟩

def Enc (n : Nat) (l : List Nat) (s : St) : Prop :=
  getRel l 50 = M n (fun x _ _ => decide (x < s.p)) ∧ getRel l 51 = M n (fun x y _ => s.S x y) ∧
  getRel l 52 = M n (fun x y _ => s.O x y) ∧ getRel l 56 = M n (fun _ _ _ => s.D)

theorem enc_step (n m : Nat) (l : List Nat) (s : St) (h : Enc n l s) :
    Enc n (PEqualNP.UniformTemplate.round n 3 m T l) (stepA n m s) ∧
    getRel (PEqualNP.UniformTemplate.round n 3 m T l) 57 = M n (fun _ _ _ => !(stepA n m s).D) := by
  obtain ⟨h50, h51, h52, h56⟩ := h
  obtain ⟨e50, e51, e52, e56, e57⟩ := step_ok n m l s.p s.S s.O s.D h50 h51 h52 h56
  exact ⟨⟨e50, e51, e52, e56⟩, e57⟩

theorem maskOf_false (N : Nat) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, Nat.zero_testBit, Bool.and_false]

theorem M_false (n : Nat) : M n (fun _ _ _ => false) = 0 := maskOf_false _

theorem enc_init (n : Nat) : Enc n (T.map fun _ => 0) st0 := by
  have h0 : M n (fun x _ _ => decide (x < 0)) = M n (fun _ _ _ => false) := by
    apply M_congr
    intro x y z _ _ _
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · show getRel (T.map fun _ => 0) 50 = M n (fun x _ _ => decide (x < 0))
    rw [h0, M_false]
    rfl
  · exact (M_false n).symm
  · exact (M_false n).symm
  · exact (M_false n).symm

theorem iter_succ (n r m : Nat) (rs : List Rule) : ∀ (k : Nat) (s : List Nat),
    iter n r m rs (k + 1) s = PEqualNP.UniformTemplate.round n r m rs (iter n r m rs k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show iter n r m rs (k + 1) (PEqualNP.UniformTemplate.round n r m rs s) = _
    rw [ih]
    rfl


theorem enc_iter (n m : Nat) : ∀ k, Enc n (iter n 3 m T k (T.map fun _ => 0)) ((stepA n m)^[k] st0) := by
  intro k
  induction k with
  | zero => exact enc_init n
  | succ k ih =>
    rw [iter_succ, Function.iterate_succ_apply']
    exact (enc_step n m _ _ ih).1

theorem answer_eq (n m : Nat) (hn : 1 ≤ n) :
    answer n 3 m T = !((stepA n m)^[57 * n ^ 3] st0).D := by
  have hpos : 1 ≤ 57 * n ^ 3 := by
    have := Nat.one_le_pow 3 n hn
    omega
  obtain ⟨K, hK⟩ : ∃ K, 57 * n ^ 3 = K + 1 := ⟨57 * n ^ 3 - 1, by omega⟩
  have e : answer n 3 m T = (getRel (iter n 3 m T (57 * n ^ 3) (T.map fun _ => 0)) 57 == 2 ^ (n ^ 3) - 1) := rfl
  rw [e, hK, iter_succ, (enc_step n m _ _ (enc_iter n m K)).2, ← Function.iterate_succ_apply' (stepA n m)]
  unfold M
  have hN : 0 < n ^ 3 := pow_pos (by omega) 3
  generalize ((stepA n m)^[K.succ] st0).D = b
  cases b
  · simp only [Bool.not_false]
    exact (maskOf_full _ _).mpr (fun t _ => rfl)
  · simp only [Bool.not_true]
    rw [Bool.eq_false_iff]
    intro h
    have := (maskOf_full _ _).mp h 0 hN
    simp at this

def Good (n m : Nat) (col : Nat → Nat) (s : St) : Prop :=
  s.D = false ∧ ∀ x y, x < n → y < n →
    (s.S x y = true → nb n m s.p x = true ∧ nb n m s.p y = true ∧ col x = col y) ∧
    (s.O x y = true → nb n m s.p x = true ∧ nb n m s.p y = true ∧ col x ≠ col y)

theorem nb_col (n m p x : Nat) (col : Nat → Nat)
    (hcol : ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v) (hx : x < n)
    (h : nb n m p x = true) : p < n ∧ col x ≠ col p := by
  unfold nb at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, hcol x p hx h.1 h.2⟩

theorem good_S1O1 (n m : Nat) (col : Nat → Nat) (s : St)
    (hcol : ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v) (h3 : ∀ u, col u < 3)
    (hg : Good n m col s) (x y : Nat) (hx : x < n) (hy : y < n) :
    (S1 n m s.p s.S s.O x y = true → nb n m s.p x = true ∧ nb n m s.p y = true ∧ col x = col y) ∧
    (O1 n m s.p s.S s.O x y = true → nb n m s.p x = true ∧ nb n m s.p y = true ∧ col x ≠ col y) := by
  obtain ⟨_, hinv⟩ := hg
  constructor
  · intro h
    unfold S1 at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | ⟨h1, rfl⟩) | ⟨h1, h2⟩
    · exact (hinv x y hx hy).1 h
    · exact ⟨h1, h1, rfl⟩
    · unfold oz at h2
      rw [List.any_eq_true] at h2
      obtain ⟨v, hv, h2⟩ := h2
      rw [Bool.and_eq_true] at h2
      have hv' := List.mem_range.mp hv
      obtain ⟨hxn, hvn, hxv⟩ := (hinv x v hx hv').2 h2.1
      have hvy := hcol v y hv' hy h2.2
      obtain ⟨hp, hxp⟩ := nb_col n m s.p x col hcol hx hxn
      obtain ⟨_, hvp⟩ := nb_col n m s.p v col hcol hv' hvn
      obtain ⟨_, hyp⟩ := nb_col n m s.p y col hcol hy h1
      have := h3 x
      have := h3 y
      have := h3 v
      have := h3 s.p
      exact ⟨hxn, h1, by omega⟩
  · intro h
    unfold O1 at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | ⟨⟨h1, h2⟩, h3'⟩) | ⟨h1, h2⟩
    · exact (hinv x y hx hy).2 h
    · exact ⟨h1, h2, hcol x y hx hy h3'⟩
    · unfold oz at h2
      rw [List.any_eq_true] at h2
      obtain ⟨v, hv, h2⟩ := h2
      rw [Bool.and_eq_true] at h2
      have hv' := List.mem_range.mp hv
      obtain ⟨hxn, _, hxv⟩ := (hinv x v hx hv').1 h2.1
      have hvy := hcol v y hv' hy h2.2
      exact ⟨hxn, h1, by omega⟩

theorem good_step (n m : Nat) (col : Nat → Nat)
    (hcol : ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v) (h3 : ∀ u, col u < 3)
    (s : St) (hg : Good n m col s) : Good n m col (stepA n m s) := by
  have hS := good_S1O1 n m col s hcol h3 hg
  obtain ⟨hD, _⟩ := hg
  refine ⟨?_, ?_⟩
  · show (s.D || dd n m s.p s.S s.O) = false
    rw [hD, Bool.false_or]
    unfold dd
    rw [List.any_eq_false]
    intro u hu h
    have hu' := List.mem_range.mp hu
    exact ((hS u u hu' hu').2 h).2.2 rfl
  · intro x y hx hy
    cases hc : chg n m s.p s.S s.O
    · simp [stepA, hc]
    · simpa [stepA, hc] using hS x y hx hy

theorem good_iter (n m : Nat) (col : Nat → Nat)
    (hcol : ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v) (h3 : ∀ u, col u < 3) :
    ∀ k, Good n m col ((stepA n m)^[k] st0) := by
  intro k
  induction k with
  | zero => exact ⟨rfl, fun x y _ _ => ⟨fun h => by simp [st0] at h, fun h => by simp [st0] at h⟩⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact good_step n m col hcol h3 _ ih

theorem sound (n m : Nat) (hn : 1 ≤ n) (h : threeCol n m = true) : answer n 3 m T = true := by
  unfold threeCol at h
  rw [List.any_eq_true] at h
  obtain ⟨c, _, hc⟩ := h
  have hcol : ∀ u v, u < n → v < n → adj m u v = true → dig 3 c (u + 1) ≠ dig 3 c (v + 1) := by
    intro u v hu hv ha heq
    rw [List.all_eq_true] at hc
    have h1 := hc u (List.mem_range.mpr hu)
    rw [List.all_eq_true] at h1
    have h2 := h1 v (List.mem_range.mpr hv)
    rw [ha, heq] at h2
    simp at h2
  have h3 : ∀ u, dig 3 c (u + 1) < 3 := fun u => Nat.mod_lt _ (by norm_num)
  rw [answer_eq n m hn, (good_iter n m (fun u => dig 3 c (u + 1)) hcol h3 _).1]
  rfl

theorem closed (n m : Nat) (s : St) (hc : chg n m s.p s.S s.O = false) (x y : Nat) (hx : x < n) (hy : y < n) :
    (S1 n m s.p s.S s.O x y = true → s.S x y = true) ∧ (O1 n m s.p s.S s.O x y = true → s.O x y = true) := by
  unfold chg at hc
  rw [List.any_eq_false] at hc
  have h1 := hc x (List.mem_range.mpr hx)
  rw [Bool.not_eq_true, List.any_eq_false] at h1
  have h2 := h1 y (List.mem_range.mpr hy)
  constructor
  · intro h
    by_contra hS
    apply h2
    rw [Bool.not_eq_true] at hS
    simp [h, hS]
  · intro h
    by_contra hO
    apply h2
    rw [Bool.not_eq_true] at hO
    simp [h, hO]

theorem cl1 (n m : Nat) (s : St) (hc : chg n m s.p s.S s.O = false) (x : Nat) (hx : x < n)
    (h : nb n m s.p x = true) : s.S x x = true := by
  apply (closed n m s hc x x hx hx).1
  unfold S1
  rw [h]
  simp

theorem cl2 (n m : Nat) (s : St) (hc : chg n m s.p s.S s.O = false) (x z y : Nat) (hx : x < n) (hz : z < n)
    (hy : y < n) (h1 : s.S x z = true) (h2 : adj m z y = true) (h3 : nb n m s.p y = true) : s.O x y = true := by
  apply (closed n m s hc x y hx hy).2
  have ho : oz n m s.S x y = true := by
    unfold oz
    rw [List.any_eq_true]
    exact ⟨z, List.mem_range.mpr hz, by rw [h1, h2]; rfl⟩
  unfold O1
  rw [ho, h3]
  simp

theorem cl3 (n m : Nat) (s : St) (hc : chg n m s.p s.S s.O = false) (x z y : Nat) (hx : x < n) (hz : z < n)
    (hy : y < n) (h1 : s.O x z = true) (h2 : adj m z y = true) (h3 : nb n m s.p y = true) : s.S x y = true := by
  apply (closed n m s hc x y hx hy).1
  have ho : oz n m s.O x y = true := by
    unfold oz
    rw [List.any_eq_true]
    exact ⟨z, List.mem_range.mpr hz, by rw [h1, h2]; rfl⟩
  unfold S1
  rw [ho, h3]
  simp

theorem dead_of (n m : Nat) (s : St) (a : Nat) (ha : a < n) (h : s.O a a = true) : (stepA n m s).D = true := by
  show (s.D || dd n m s.p s.S s.O) = true
  have hd : dd n m s.p s.S s.O = true := by
    unfold dd
    rw [List.any_eq_true]
    exact ⟨a, List.mem_range.mpr ha, by unfold O1; rw [h]; simp⟩
  rw [hd, Bool.or_true]

theorem nb_of (n m p v x : Nat) (hp : p = v) (hv : v < n) (h : adj m x v = true) : nb n m p x = true := by
  unfold nb
  rw [hp, h]
  simp [hv]

theorem cert_tri (n m v a b c : Nat) (hv : v < n) (ha : a < n) (hb : b < n) (hc : c < n)
    (hav : adj m a v = true) (hbv : adj m b v = true) (hcv : adj m c v = true)
    (hab : adj m a b = true) (hbc : adj m b c = true) (hca : adj m c a = true) :
    ∀ s : St, s.p = v → chg n m s.p s.S s.O = false → (stepA n m s).D = true := by
  intro s hp hch
  have e1 := cl1 n m s hch a ha (nb_of n m _ v a hp hv hav)
  have e2 := cl2 n m s hch a a b ha ha hb e1 hab (nb_of n m _ v b hp hv hbv)
  have e3 := cl3 n m s hch a b c ha hb hc e2 hbc (nb_of n m _ v c hp hv hcv)
  have e4 := cl2 n m s hch a c a ha hc ha e3 hca (nb_of n m _ v a hp hv hav)
  exact dead_of n m s a ha e4

theorem cert_cyc (n m v a b c d e : Nat) (hv : v < n) (ha : a < n) (hb : b < n) (hc : c < n)
    (hd : d < n) (he : e < n)
    (hav : adj m a v = true) (hbv : adj m b v = true) (hcv : adj m c v = true)
    (hdv : adj m d v = true) (hev : adj m e v = true)
    (hab : adj m a b = true) (hbc : adj m b c = true) (hcd : adj m c d = true)
    (hde : adj m d e = true) (hea : adj m e a = true) :
    ∀ s : St, s.p = v → chg n m s.p s.S s.O = false → (stepA n m s).D = true := by
  intro s hp hch
  have e1 := cl1 n m s hch a ha (nb_of n m _ v a hp hv hav)
  have e2 := cl2 n m s hch a a b ha ha hb e1 hab (nb_of n m _ v b hp hv hbv)
  have e3 := cl3 n m s hch a b c ha hb hc e2 hbc (nb_of n m _ v c hp hv hcv)
  have e4 := cl2 n m s hch a c d ha hc hd e3 hcd (nb_of n m _ v d hp hv hdv)
  have e5 := cl3 n m s hch a d e ha hd he e4 hde (nb_of n m _ v e hp hv hev)
  have e6 := cl2 n m s hch a e a ha he ha e5 hea (nb_of n m _ v a hp hv hav)
  exact dead_of n m s a ha e6

def cnt (n : Nat) (R : Nat → Nat → Bool) : Nat :=
  ((Finset.range n ×ˢ Finset.range n).filter (fun q => R q.1 q.2 = true)).card

theorem cnt_le (n : Nat) (R : Nat → Nat → Bool) : cnt n R ≤ n * n := by
  unfold cnt
  calc _ ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_filter_le _ _
    _ = n * n := by simp

theorem cnt_mono (n : Nat) (R R' : Nat → Nat → Bool)
    (h : ∀ x y, x < n → y < n → R x y = true → R' x y = true) : cnt n R ≤ cnt n R' := by
  unfold cnt
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
  exact ⟨hq.1, h _ _ hq.1.1 hq.1.2 hq.2⟩

theorem cnt_lt (n : Nat) (R R' : Nat → Nat → Bool)
    (h : ∀ x y, x < n → y < n → R x y = true → R' x y = true)
    (x y : Nat) (hx : x < n) (hy : y < n) (h1 : R' x y = true) (h2 : R x y = false) : cnt n R < cnt n R' := by
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(x, y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hx, hy⟩, h1⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      rw [h2]
      simp
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
    exact ⟨hq.1, h _ _ hq.1.1 hq.1.2 hq.2⟩

theorem cnt_false (n : Nat) (R : Nat → Nat → Bool) (h : ∀ x y, R x y = false) : cnt n R = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q _
  rw [h]
  simp

def Phi (n : Nat) (s : St) : Nat := s.p * (2 * (n * n) + 1) + cnt n s.S + cnt n s.O

theorem phi_step (n m : Nat) (s : St) : Phi n s + 1 ≤ Phi n (stepA n m s) := by
  unfold Phi
  have hS := cnt_le n s.S
  have hO := cnt_le n s.O
  have monoS : ∀ x y, x < n → y < n → s.S x y = true → S1 n m s.p s.S s.O x y = true := by
    intro x y _ _ h
    unfold S1
    rw [h]
    simp
  have monoO : ∀ x y, x < n → y < n → s.O x y = true → O1 n m s.p s.S s.O x y = true := by
    intro x y _ _ h
    unfold O1
    rw [h]
    simp
  cases hc : chg n m s.p s.S s.O
  · have e1 : (stepA n m s).p = s.p + 1 := by simp [stepA, hc]
    have e2 : cnt n (stepA n m s).S = 0 := cnt_false _ _ (fun x y => by simp [stepA, hc])
    have e3 : cnt n (stepA n m s).O = 0 := cnt_false _ _ (fun x y => by simp [stepA, hc])
    rw [e1, e2, e3, Nat.add_mul, one_mul]
    omega
  · have e1 : (stepA n m s).p = s.p := by simp [stepA, hc]
    have eS : (stepA n m s).S = S1 n m s.p s.S s.O := by
      funext x y
      simp [stepA, hc]
    have eO : (stepA n m s).O = O1 n m s.p s.S s.O := by
      funext x y
      simp [stepA, hc]
    rw [e1, eS, eO]
    unfold chg at hc
    rw [List.any_eq_true] at hc
    obtain ⟨x, hx, hc⟩ := hc
    rw [List.any_eq_true] at hc
    obtain ⟨y, hy, hc⟩ := hc
    have hx' := List.mem_range.mp hx
    have hy' := List.mem_range.mp hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
    have m1 := cnt_mono n s.S (S1 n m s.p s.S s.O) monoS
    have m2 := cnt_mono n s.O (O1 n m s.p s.S s.O) monoO
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := cnt_lt n s.S (S1 n m s.p s.S s.O) monoS x y hx' hy' h1 h2
      omega
    · have := cnt_lt n s.O (O1 n m s.p s.S s.O) monoO x y hx' hy' h1 h2
      omega

theorem phi_ge (n m : Nat) : ∀ k, k ≤ Phi n ((stepA n m)^[k] st0) := by
  intro k
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := phi_step n m ((stepA n m)^[k] st0)
    omega

theorem phi_le (n : Nat) (s : St) : Phi n s ≤ s.p * (2 * (n * n) + 1) + 2 * (n * n) := by
  unfold Phi
  have := cnt_le n s.S
  have := cnt_le n s.O
  omega

theorem D_mono (n m j : Nat) (h : ((stepA n m)^[j] st0).D = true) :
    ∀ k, j ≤ k → ((stepA n m)^[k] st0).D = true := by
  intro k hjk
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact h
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · rw [Function.iterate_succ_apply']
      show (_ || _) = true
      rw [ih (by omega)]
      rfl
    · have : j = k + 1 := by omega
      subst this
      exact h

theorem reach (n m v : Nat) : ∀ K, v < ((stepA n m)^[K] st0).p →
    ∃ k, k < K ∧ ((stepA n m)^[k] st0).p = v ∧
      chg n m ((stepA n m)^[k] st0).p ((stepA n m)^[k] st0).S ((stepA n m)^[k] st0).O = false := by
  intro K
  induction K with
  | zero =>
    intro h
    simp [st0] at h
  | succ K ih =>
    intro h
    by_cases hK : v < ((stepA n m)^[K] st0).p
    · obtain ⟨k, hk, h1, h2⟩ := ih hK
      exact ⟨k, by omega, h1, h2⟩
    · rw [Function.iterate_succ_apply'] at h
      have hp : (stepA n m ((stepA n m)^[K] st0)).p =
          if chg n m ((stepA n m)^[K] st0).p ((stepA n m)^[K] st0).S ((stepA n m)^[K] st0).O = true
          then ((stepA n m)^[K] st0).p else ((stepA n m)^[K] st0).p + 1 := rfl
      cases hc : chg n m ((stepA n m)^[K] st0).p ((stepA n m)^[K] st0).S ((stepA n m)^[K] st0).O
      · rw [hp, hc] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨K, by omega, by omega, hc⟩
      · rw [hp, hc] at h
        simp only [↓reduceIte] at h
        omega

theorem complete (n m v : Nat) (hn : 1 ≤ n) (hv : v < n)
    (hcert : ∀ s : St, s.p = v → chg n m s.p s.S s.O = false → (stepA n m s).D = true) :
    answer n 3 m T = false := by
  rw [answer_eq n m hn]
  have hK : v < ((stepA n m)^[57 * n ^ 3] st0).p := by
    by_contra hle
    push_neg at hle
    have h1 := phi_ge n m (57 * n ^ 3)
    have h2 := phi_le n ((stepA n m)^[57 * n ^ 3] st0)
    have h3 : ((stepA n m)^[57 * n ^ 3] st0).p * (2 * (n * n) + 1) ≤ (n - 1) * (2 * (n * n) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : (n - 1) * (2 * (n * n) + 1) + 2 * (n * n) < 57 * n ^ 3 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring_nf
      nlinarith [sq_nonneg k]
    omega
  obtain ⟨k, hk, hp, hc⟩ := reach n m v _ hK
  have hD := hcert _ hp hc
  rw [← Function.iterate_succ_apply' (stepA n m)] at hD
  rw [D_mono n m (k + 1) hD (57 * n ^ 3) (by omega)]
  rfl

def triOK (n m v a b c : Nat) : Bool :=
  decide (v < n ∧ a < n ∧ b < n ∧ c < n) && adj m a v && adj m b v && adj m c v &&
    adj m a b && adj m b c && adj m c a

def cycOK (n m v a b c d e : Nat) : Bool :=
  decide (v < n ∧ a < n ∧ b < n ∧ c < n ∧ d < n ∧ e < n) && adj m a v && adj m b v && adj m c v &&
    adj m d v && adj m e v && adj m a b && adj m b c && adj m c d && adj m d e && adj m e a

def certW (n m w : Nat) : Bool :=
  if w % 2 = 0 then triOK n m (w / 2 % 8) (w / 16 % 8) (w / 128 % 8) (w / 1024 % 8)
  else cycOK n m (w / 2 % 8) (w / 16 % 8) (w / 128 % 8) (w / 1024 % 8) (w / 8192 % 8) (w / 65536 % 8)

def colOK (n m c : Nat) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v => !(adj m u v && dig 3 c (u + 1) == dig 3 c (v + 1))

def okCert (n m e : Nat) : Bool := if e < 3 ^ n then colOK n m e else certW n m (e - 3 ^ n)

theorem okCert_spec (n m e : Nat) (hn : 1 ≤ n) (h : okCert n m e = true) :
    (answer n 3 m T == threeCol n m) = true := by
  unfold okCert at h
  split at h
  · have h3 : threeCol n m = true := by
      unfold threeCol
      rw [List.any_eq_true]
      exact ⟨e, List.mem_range.mpr (by assumption), h⟩
    rw [sound n m hn h3, h3]
    rfl
  · have hA : answer n 3 m T = false := by
      unfold certW at h
      split at h
      · unfold triOK at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hv, ha, hb, hc⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
        exact complete n m _ hn hv (cert_tri n m _ _ _ _ hv ha hb hc h1 h2 h3 h4 h5 h6)
      · unfold cycOK at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, ha, hb, hc, hd, he⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
        exact complete n m _ hn hv (cert_cyc n m _ _ _ _ _ _ hv ha hb hc hd he h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    have hT : threeCol n m = false := by
      cases h3 : threeCol n m
      · rfl
      · have := sound n m hn h3
        rw [hA] at this
        exact absurd this (by simp)
    rw [hA, hT]
    rfl

def chkL (n m0 : Nat) : List Nat → Bool
  | [] => true
  | e :: es => okCert n m0 e && chkL n (m0 + 1) es

theorem chkL_spec (n : Nat) : ∀ (L : List Nat) (m0 : Nat), chkL n m0 L = true →
    ∀ m, m0 ≤ m → m < m0 + L.length → ∃ e, okCert n m e = true := by
  intro L
  induction L with
  | nil =>
    intro m0 _ m h1 h2
    simp at h2
    omega
  | cons e es ih =>
    intro m0 h m h1 h2
    simp only [chkL, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3
      exact ⟨e, h.1⟩
    · exact ih (m0 + 1) h.2 m (by omega) (by simp at h2; omega)

def AllOK (n a b : Nat) : Prop := ∀ m, a ≤ m → m < b → ∃ e, okCert n m e = true

theorem allOK_of (n m0 b : Nat) (L : List Nat) (hl : m0 + L.length = b) (h : chkL n m0 L = true) :
    AllOK n m0 b := fun m h1 h2 => chkL_spec n L m0 h m h1 (by omega)

theorem allOK_join (n a b c : Nat) (h1 : AllOK n a b) (h2 : AllOK n b c) : AllOK n a c :=
  fun m ha hc => if hb : m < b then h1 m ha hb else h2 m (by omega) hc
def L1 : List Nat := [
  0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C1 : chkL 1 0 L1 = true := by decide +kernel

theorem A1 : AllOK 1 0 1 := allOK_of 1 0 1 L1 (by decide +kernel) C1

def L2 : List Nat := [
  0, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C2 : chkL 2 0 L2 = true := by decide +kernel

theorem A2 : AllOK 2 0 2 := allOK_of 2 0 2 L2 (by decide +kernel) C2

def L3 : List Nat := [
  0, 1, 1, 1, 3, 3, 4, 5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C3 : chkL 3 0 L3 = true := by decide +kernel

theorem A3 : AllOK 3 0 8 := allOK_of 3 0 8 L3 (by decide +kernel) C3

def L4 : List Nat := [
  0, 1, 1, 1, 3, 3, 4, 5, 1, 1, 1, 1, 4, 5, 4, 5, 3, 3, 4, 5, 3, 3, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 9, 10, 9, 11, 9, 10, 9, 11, 10, 10, 11, 11, 10, 10, 11, 11,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 3425]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C4 : chkL 4 0 L4 = true := by decide +kernel

theorem A4 : AllOK 4 0 64 := allOK_of 4 0 64 L4 (by decide +kernel) C4

def L5 : List Nat := [
  0, 1, 1, 1, 3, 3, 4, 5, 1, 1, 1, 1, 4, 5, 4, 5, 3, 3, 4, 5, 3, 3, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 9, 10, 9, 11, 9, 10, 9, 11, 10, 10, 11, 11, 10, 10, 11, 11,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 3587, 1, 1, 1, 1, 4, 5, 4, 5,
  1, 1, 1, 1, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 34,
  13, 14, 14, 14, 16, 16, 17, 3587, 3, 3, 4, 5, 3, 3, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  3, 3, 4, 5, 3, 3, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 32, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 3587,
  4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 32,
  13, 14, 14, 14, 16, 16, 17, 34, 13, 14, 14, 14, 16, 16, 17, 3587, 9, 10, 9, 11, 9, 10, 9, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 38,
  9, 10, 9, 11, 9, 10, 9, 11, 10, 10, 11, 11, 10, 10, 11, 11, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 3587, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11,
  13, 14, 14, 14, 16, 16, 17, 38, 13, 14, 14, 14, 16, 16, 17, 38, 10, 10, 11, 11, 10, 10, 11, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 46, 13, 14, 14, 14, 16, 16, 17, 3587,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 48,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 3587, 13, 14, 14, 14, 16, 16, 17, 4611,
  13, 14, 14, 14, 16, 16, 17, 4611, 13, 14, 14, 14, 16, 16, 17, 4611, 13, 14, 14, 14, 16, 16, 17, 4611,
  13, 14, 14, 14, 16, 16, 17, 4611, 13, 14, 14, 14, 16, 16, 17, 4611, 13, 14, 14, 14, 16, 16, 17, 4611,
  13, 14, 14, 14, 16, 16, 17, 3587, 27, 28, 28, 28, 30, 30, 31, 32, 27, 29, 29, 29, 30, 30, 32, 32,
  27, 28, 28, 28, 33, 33, 34, 34, 27, 29, 29, 29, 33, 33, 35, 38, 27, 28, 28, 28, 30, 30, 31, 32,
  27, 29, 29, 29, 30, 30, 32, 32, 27, 28, 28, 28, 33, 33, 34, 34, 27, 29, 29, 29, 33, 33, 35, 3587,
  28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34,
  29, 29, 29, 29, 35, 38, 35, 38, 28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32,
  28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 47, 35, 3587, 30, 30, 31, 32, 30, 30, 31, 32,
  30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 42, 33, 33, 35, 42,
  30, 30, 31, 32, 30, 30, 31, 32, 30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34,
  33, 33, 35, 51, 33, 33, 35, 3587, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 4739, 35, 4739, 35, 4739, 35, 4739, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 4739, 35, 4739, 35, 4739, 35, 3587,
  36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38, 36, 37, 36, 38, 36, 37, 36, 38,
  36, 38, 36, 38, 36, 38, 36, 38, 45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 48, 45, 47, 45, 48,
  45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 51, 45, 47, 45, 3587, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 4755, 4755, 47, 47, 4755, 4755, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 4755, 4755, 47, 47, 4755, 3587, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 4757, 4757, 4757, 4757, 51, 51, 51, 51, 4757, 4757, 4757, 3587,
  40, 41, 41, 41, 43, 43, 44, 4611, 41, 41, 41, 41, 44, 50, 44, 4611, 43, 43, 44, 52, 43, 43, 44, 4611,
  44, 4739, 44, 4739, 44, 4739, 44, 4611, 49, 50, 49, 52, 49, 50, 49, 4611, 50, 50, 4755, 4755, 50, 50, 4755, 4611,
  52, 52, 52, 52, 4757, 4757, 4757, 4611, 53, 4739, 4755, 4739, 4757, 4739, 4755, 3587]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C5 : chkL 5 0 L5 = true := by decide +kernel

theorem A5 : AllOK 5 0 1024 := allOK_of 5 0 1024 L5 (by decide +kernel) C5

def L6_0 : List Nat := [
  0, 1, 1, 1, 3, 3, 4, 5, 1, 1, 1, 1, 4, 5, 4, 5, 3, 3, 4, 5, 3, 3, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 9, 10, 9, 11, 9, 10, 9, 11, 10, 10, 11, 11, 10, 10, 11, 11,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073, 1, 1, 1, 1, 4, 5, 4, 5,
  1, 1, 1, 1, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 34,
  13, 14, 14, 14, 16, 16, 17, 4073, 3, 3, 4, 5, 3, 3, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  3, 3, 4, 5, 3, 3, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 32, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073,
  4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 32,
  13, 14, 14, 14, 16, 16, 17, 34, 13, 14, 14, 14, 16, 16, 17, 4073, 9, 10, 9, 11, 9, 10, 9, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 38,
  9, 10, 9, 11, 9, 10, 9, 11, 10, 10, 11, 11, 10, 10, 11, 11, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 4073, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11,
  13, 14, 14, 14, 16, 16, 17, 38, 13, 14, 14, 14, 16, 16, 17, 38, 10, 10, 11, 11, 10, 10, 11, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 46, 13, 14, 14, 14, 16, 16, 17, 4073,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 48,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 4073, 27, 28, 28, 28, 30, 30, 31, 32, 27, 29, 29, 29, 30, 30, 32, 32,
  27, 28, 28, 28, 33, 33, 34, 34, 27, 29, 29, 29, 33, 33, 35, 38, 27, 28, 28, 28, 30, 30, 31, 32,
  27, 29, 29, 29, 30, 30, 32, 32, 27, 28, 28, 28, 33, 33, 34, 34, 27, 29, 29, 29, 33, 33, 35, 4073,
  28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34,
  29, 29, 29, 29, 35, 38, 35, 38, 28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32,
  28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 47, 35, 4073, 30, 30, 31, 32, 30, 30, 31, 32,
  30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 42, 33, 33, 35, 42,
  30, 30, 31, 32, 30, 30, 31, 32, 30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34,
  33, 33, 35, 51, 33, 33, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 5225, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 4073,
  36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38, 36, 37, 36, 38, 36, 37, 36, 38,
  36, 38, 36, 38, 36, 38, 36, 38, 45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 48, 45, 47, 45, 48,
  45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 51, 45, 47, 45, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 5241, 5241, 47, 47, 5241, 5241, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 5241, 5241, 47, 47, 5241, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 5243, 5243, 5243, 5243, 51, 51, 51, 51, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_0 : chkL 6 0 L6_0 = true := by decide +kernel

theorem A6_0 : AllOK 6 0 1024 := allOK_of 6 0 1024 L6_0 (by decide +kernel) C6_0

def L6_1 : List Nat := [
  1, 1, 1, 1, 4, 5, 4, 5, 1, 1, 1, 1, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11,
  13, 14, 14, 14, 16, 16, 17, 34, 13, 14, 14, 14, 16, 16, 17, 4073, 1, 1, 1, 1, 4, 5, 4, 5,
  1, 1, 1, 1, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 34,
  13, 14, 14, 14, 16, 16, 17, 4073, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 13, 14, 14, 14, 16, 16, 17, 32,
  13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 34, 13, 14, 14, 14, 16, 16, 17, 4073,
  4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 32,
  13, 14, 14, 14, 16, 16, 17, 34, 13, 14, 14, 14, 16, 16, 17, 4073, 10, 10, 11, 11, 10, 10, 11, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 38, 13, 14, 14, 14, 16, 16, 17, 38,
  10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 46,
  13, 14, 14, 14, 16, 16, 17, 4073, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11,
  13, 14, 14, 14, 16, 16, 17, 38, 13, 14, 14, 14, 16, 16, 17, 38, 10, 10, 11, 11, 10, 10, 11, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 46, 13, 14, 14, 14, 16, 16, 17, 4073,
  13, 14, 14, 14, 16, 16, 17, 88, 13, 14, 14, 14, 16, 16, 17, 88, 13, 14, 14, 14, 16, 16, 17, 88,
  13, 14, 14, 14, 16, 16, 17, 88, 13, 14, 14, 14, 16, 16, 17, 100, 13, 14, 14, 14, 16, 16, 17, 100,
  13, 14, 14, 14, 16, 16, 17, 115, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 4073, 28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32,
  28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 38, 35, 38, 28, 28, 28, 28, 31, 32, 31, 32,
  29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 47, 35, 4073,
  28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34,
  29, 29, 29, 29, 35, 38, 35, 38, 28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32,
  28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 47, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 88, 35, 88, 35, 88, 35, 88,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 97, 35, 106, 35, 97, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 5225, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 4073,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 100, 100, 47, 47, 100, 100,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 103, 106, 47, 47, 103, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 5241, 5241, 47, 47, 5241, 5241, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 5241, 5241, 47, 47, 5241, 4073, 40, 41, 41, 41, 43, 43, 44, 88, 41, 41, 41, 41, 44, 50, 44, 88,
  43, 43, 44, 52, 43, 43, 44, 88, 44, 88, 44, 88, 44, 88, 44, 88, 49, 50, 49, 52, 49, 50, 49, 100,
  50, 50, 100, 100, 50, 50, 100, 100, 52, 52, 52, 52, 5243, 5243, 5243, 5243, 53, 106, 106, 106, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_1 : chkL 6 1024 L6_1 = true := by decide +kernel

theorem A6_1 : AllOK 6 0 2048 :=
  allOK_join 6 0 1024 2048 A6_0 (allOK_of 6 1024 2048 L6_1 (by decide +kernel) C6_1)

def L6_2 : List Nat := [
  3, 3, 4, 5, 3, 3, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 3, 3, 4, 5, 3, 3, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 32,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073, 4, 5, 4, 5, 4, 5, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 34,
  13, 14, 14, 14, 16, 16, 17, 4073, 3, 3, 4, 5, 3, 3, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  3, 3, 4, 5, 3, 3, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 32, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073,
  4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 32,
  13, 14, 14, 14, 16, 16, 17, 34, 13, 14, 14, 14, 16, 16, 17, 4073, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 48, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 86, 13, 14, 14, 14, 16, 16, 17, 86,
  13, 14, 14, 14, 16, 16, 17, 86, 13, 14, 14, 14, 16, 16, 17, 86, 13, 14, 14, 14, 16, 16, 17, 102,
  13, 14, 14, 14, 16, 16, 17, 113, 13, 14, 14, 14, 16, 16, 17, 102, 13, 14, 14, 14, 16, 16, 17, 4073,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 48,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 4073, 30, 30, 31, 32, 30, 30, 31, 32, 30, 30, 32, 32, 30, 30, 32, 32,
  33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 42, 33, 33, 35, 42, 30, 30, 31, 32, 30, 30, 31, 32,
  30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 51, 33, 33, 35, 4073,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 86, 35, 86, 35, 86, 35, 86, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 95, 35, 95, 35, 104, 35, 4073, 30, 30, 31, 32, 30, 30, 31, 32,
  30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 42, 33, 33, 35, 42,
  30, 30, 31, 32, 30, 30, 31, 32, 30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34,
  33, 33, 35, 51, 33, 33, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 5225, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 4073,
  39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48,
  51, 51, 51, 51, 102, 102, 102, 102, 51, 51, 51, 51, 103, 104, 103, 4073, 40, 41, 41, 41, 43, 43, 44, 86,
  41, 41, 41, 41, 44, 50, 44, 86, 43, 43, 44, 52, 43, 43, 44, 86, 44, 86, 44, 86, 44, 86, 44, 86,
  49, 50, 49, 52, 49, 50, 49, 102, 50, 50, 5241, 5241, 50, 50, 5241, 5241, 52, 52, 52, 52, 102, 102, 102, 102,
  53, 104, 5241, 5241, 104, 104, 5241, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 5243, 5243, 5243, 5243, 51, 51, 51, 51, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_2 : chkL 6 2048 L6_2 = true := by decide +kernel

theorem A6_2 : AllOK 6 0 3072 :=
  allOK_join 6 0 2048 3072 A6_1 (allOK_of 6 2048 3072 L6_2 (by decide +kernel) C6_2)

def L6_3 : List Nat := [
  4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 32,
  13, 14, 14, 14, 16, 16, 17, 34, 13, 14, 14, 14, 16, 16, 17, 4073, 4, 5, 4, 5, 4, 5, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 34,
  13, 14, 14, 14, 16, 16, 17, 4073, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 13, 14, 14, 14, 16, 16, 17, 32,
  13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 34, 13, 14, 14, 14, 16, 16, 17, 4073,
  4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5,
  4, 5, 4, 5, 4, 5, 4, 5, 13, 14, 14, 14, 16, 16, 17, 32, 13, 14, 14, 14, 16, 16, 17, 32,
  13, 14, 14, 14, 16, 16, 17, 34, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 86,
  13, 14, 14, 14, 16, 16, 17, 86, 13, 14, 14, 14, 16, 16, 17, 86, 13, 14, 14, 14, 16, 16, 17, 86,
  13, 14, 14, 14, 16, 16, 17, 113, 13, 14, 14, 14, 16, 16, 17, 113, 13, 14, 14, 14, 16, 16, 17, 115,
  13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 86, 13, 14, 14, 14, 16, 16, 17, 86,
  13, 14, 14, 14, 16, 16, 17, 86, 13, 14, 14, 14, 16, 16, 17, 86, 13, 14, 14, 14, 16, 16, 17, 113,
  13, 14, 14, 14, 16, 16, 17, 113, 13, 14, 14, 14, 16, 16, 17, 140, 13, 14, 14, 14, 16, 16, 17, 4073,
  13, 14, 14, 14, 16, 16, 17, 88, 13, 14, 14, 14, 16, 16, 17, 88, 13, 14, 14, 14, 16, 16, 17, 88,
  13, 14, 14, 14, 16, 16, 17, 88, 13, 14, 14, 14, 16, 16, 17, 115, 13, 14, 14, 14, 16, 16, 17, 142,
  13, 14, 14, 14, 16, 16, 17, 115, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 86, 35, 86, 35, 86, 35, 86, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 95, 35, 95, 35, 97, 35, 4073,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 86, 35, 86, 35, 86, 35, 86, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 95, 35, 95, 35, 104, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 88, 35, 88, 35, 88, 35, 88,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 97, 35, 106, 35, 97, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 5225, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 4073,
  40, 41, 41, 41, 43, 43, 44, 86, 41, 41, 41, 41, 44, 50, 44, 86, 43, 43, 44, 52, 43, 43, 44, 86,
  44, 86, 44, 86, 44, 86, 44, 86, 49, 50, 49, 52, 49, 50, 49, 140, 50, 50, 103, 106, 50, 50, 103, 142,
  52, 52, 52, 52, 103, 104, 103, 140, 53, 104, 103, 106, 103, 104, 103, 4073, 40, 41, 41, 41, 43, 43, 44, 86,
  41, 41, 41, 41, 44, 50, 44, 86, 43, 43, 44, 52, 43, 43, 44, 86, 44, 86, 44, 86, 44, 86, 44, 86,
  49, 50, 49, 52, 49, 50, 49, 140, 50, 50, 5241, 5241, 50, 50, 5241, 5241, 52, 52, 52, 52, 104, 104, 140, 140,
  53, 104, 5241, 5241, 104, 104, 5241, 4073, 40, 41, 41, 41, 43, 43, 44, 88, 41, 41, 41, 41, 44, 50, 44, 88,
  43, 43, 44, 52, 43, 43, 44, 88, 44, 88, 44, 88, 44, 88, 44, 88, 49, 50, 49, 52, 49, 50, 49, 142,
  50, 50, 106, 106, 50, 50, 142, 142, 52, 52, 52, 52, 5243, 5243, 5243, 5243, 53, 106, 106, 106, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_3 : chkL 6 3072 L6_3 = true := by decide +kernel

theorem A6_3 : AllOK 6 0 4096 :=
  allOK_join 6 0 3072 4096 A6_2 (allOK_of 6 3072 4096 L6_3 (by decide +kernel) C6_3)

def L6_4 : List Nat := [
  9, 10, 9, 11, 9, 10, 9, 11, 10, 10, 11, 11, 10, 10, 11, 11, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 38, 9, 10, 9, 11, 9, 10, 9, 11, 10, 10, 11, 11, 10, 10, 11, 11,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073, 10, 10, 11, 11, 10, 10, 11, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 38, 13, 14, 14, 14, 16, 16, 17, 38,
  10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 46,
  13, 14, 14, 14, 16, 16, 17, 4073, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 48, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073,
  13, 14, 14, 14, 16, 16, 17, 92, 13, 14, 14, 14, 16, 16, 17, 92, 13, 14, 14, 14, 16, 16, 17, 96,
  13, 14, 14, 14, 16, 16, 17, 119, 13, 14, 14, 14, 16, 16, 17, 92, 13, 14, 14, 14, 16, 16, 17, 92,
  13, 14, 14, 14, 16, 16, 17, 96, 13, 14, 14, 14, 16, 16, 17, 4073, 9, 10, 9, 11, 9, 10, 9, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 38,
  9, 10, 9, 11, 9, 10, 9, 11, 10, 10, 11, 11, 10, 10, 11, 11, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 4073, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11,
  13, 14, 14, 14, 16, 16, 17, 38, 13, 14, 14, 14, 16, 16, 17, 38, 10, 10, 11, 11, 10, 10, 11, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 46, 13, 14, 14, 14, 16, 16, 17, 4073,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 48,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 4073, 36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38,
  36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38, 45, 46, 45, 46, 45, 46, 45, 46,
  45, 47, 45, 48, 45, 47, 45, 48, 45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 51, 45, 47, 45, 4073,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 92, 92, 47, 47, 92, 92,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 95, 95, 47, 47, 98, 4073, 39, 39, 39, 39, 42, 42, 42, 42,
  39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 96, 96, 96, 96,
  51, 51, 51, 51, 97, 97, 98, 4073, 40, 41, 41, 41, 43, 43, 44, 92, 41, 41, 41, 41, 44, 50, 44, 92,
  43, 43, 44, 52, 43, 43, 44, 96, 44, 5225, 44, 5225, 44, 5225, 44, 5225, 49, 50, 49, 52, 49, 50, 49, 92,
  50, 50, 92, 92, 50, 50, 92, 92, 52, 52, 52, 52, 96, 96, 96, 96, 53, 5225, 98, 5225, 98, 5225, 98, 4073,
  36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38, 36, 37, 36, 38, 36, 37, 36, 38,
  36, 38, 36, 38, 36, 38, 36, 38, 45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 48, 45, 47, 45, 48,
  45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 51, 45, 47, 45, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 5241, 5241, 47, 47, 5241, 5241, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 5241, 5241, 47, 47, 5241, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 5243, 5243, 5243, 5243, 51, 51, 51, 51, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_4 : chkL 6 4096 L6_4 = true := by decide +kernel

theorem A6_4 : AllOK 6 0 5120 :=
  allOK_join 6 0 4096 5120 A6_3 (allOK_of 6 4096 5120 L6_4 (by decide +kernel) C6_4)

def L6_5 : List Nat := [
  10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 38,
  13, 14, 14, 14, 16, 16, 17, 38, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11,
  13, 14, 14, 14, 16, 16, 17, 46, 13, 14, 14, 14, 16, 16, 17, 4073, 10, 10, 11, 11, 10, 10, 11, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 38, 13, 14, 14, 14, 16, 16, 17, 38,
  10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 46,
  13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 92, 13, 14, 14, 14, 16, 16, 17, 92,
  13, 14, 14, 14, 16, 16, 17, 119, 13, 14, 14, 14, 16, 16, 17, 119, 13, 14, 14, 14, 16, 16, 17, 92,
  13, 14, 14, 14, 16, 16, 17, 92, 13, 14, 14, 14, 16, 16, 17, 127, 13, 14, 14, 14, 16, 16, 17, 4073,
  13, 14, 14, 14, 16, 16, 17, 92, 13, 14, 14, 14, 16, 16, 17, 92, 13, 14, 14, 14, 16, 16, 17, 119,
  13, 14, 14, 14, 16, 16, 17, 119, 13, 14, 14, 14, 16, 16, 17, 92, 13, 14, 14, 14, 16, 16, 17, 92,
  13, 14, 14, 14, 16, 16, 17, 146, 13, 14, 14, 14, 16, 16, 17, 4073, 10, 10, 11, 11, 10, 10, 11, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 38, 13, 14, 14, 14, 16, 16, 17, 38,
  10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 46,
  13, 14, 14, 14, 16, 16, 17, 4073, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11, 10, 10, 11, 11,
  13, 14, 14, 14, 16, 16, 17, 38, 13, 14, 14, 14, 16, 16, 17, 38, 10, 10, 11, 11, 10, 10, 11, 11,
  10, 10, 11, 11, 10, 10, 11, 11, 13, 14, 14, 14, 16, 16, 17, 46, 13, 14, 14, 14, 16, 16, 17, 4073,
  13, 14, 14, 14, 16, 16, 17, 100, 13, 14, 14, 14, 16, 16, 17, 100, 13, 14, 14, 14, 16, 16, 17, 127,
  13, 14, 14, 14, 16, 16, 17, 154, 13, 14, 14, 14, 16, 16, 17, 100, 13, 14, 14, 14, 16, 16, 17, 100,
  13, 14, 14, 14, 16, 16, 17, 127, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 4073, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 92, 92, 47, 47, 92, 92, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 95, 95, 47, 47, 98, 4073,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 92, 92, 47, 47, 92, 92,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 95, 95, 47, 47, 98, 4073, 40, 41, 41, 41, 43, 43, 44, 92,
  41, 41, 41, 41, 44, 50, 44, 92, 43, 43, 44, 52, 43, 43, 44, 146, 44, 97, 44, 106, 44, 97, 44, 154,
  49, 50, 49, 52, 49, 50, 49, 92, 50, 50, 92, 92, 50, 50, 92, 92, 52, 52, 52, 52, 97, 97, 98, 146,
  53, 97, 98, 106, 97, 97, 98, 4073, 40, 41, 41, 41, 43, 43, 44, 92, 41, 41, 41, 41, 44, 50, 44, 92,
  43, 43, 44, 52, 43, 43, 44, 146, 44, 5225, 44, 5225, 44, 5225, 44, 5225, 49, 50, 49, 52, 49, 50, 49, 92,
  50, 50, 92, 92, 50, 50, 92, 92, 52, 52, 52, 52, 98, 146, 98, 146, 53, 5225, 98, 5225, 98, 5225, 98, 4073,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 100, 100, 47, 47, 100, 100,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 103, 106, 47, 47, 103, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 5241, 5241, 47, 47, 5241, 5241, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 5241, 5241, 47, 47, 5241, 4073, 40, 41, 41, 41, 43, 43, 44, 100, 41, 41, 41, 41, 44, 50, 44, 100,
  43, 43, 44, 52, 43, 43, 44, 154, 44, 106, 44, 106, 44, 154, 44, 154, 49, 50, 49, 52, 49, 50, 49, 100,
  50, 50, 100, 100, 50, 50, 100, 100, 52, 52, 52, 52, 5243, 5243, 5243, 5243, 53, 106, 106, 106, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_5 : chkL 6 5120 L6_5 = true := by decide +kernel

theorem A6_5 : AllOK 6 0 6144 :=
  allOK_join 6 0 5120 6144 A6_4 (allOK_of 6 5120 6144 L6_5 (by decide +kernel) C6_5)

def L6_6 : List Nat := [
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 48,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 96,
  13, 14, 14, 14, 16, 16, 17, 123, 13, 14, 14, 14, 16, 16, 17, 96, 13, 14, 14, 14, 16, 16, 17, 123,
  13, 14, 14, 14, 16, 16, 17, 96, 13, 14, 14, 14, 16, 16, 17, 129, 13, 14, 14, 14, 16, 16, 17, 96,
  13, 14, 14, 14, 16, 16, 17, 4073, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 48, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073,
  13, 14, 14, 14, 16, 16, 17, 96, 13, 14, 14, 14, 16, 16, 17, 123, 13, 14, 14, 14, 16, 16, 17, 96,
  13, 14, 14, 14, 16, 16, 17, 123, 13, 14, 14, 14, 16, 16, 17, 96, 13, 14, 14, 14, 16, 16, 17, 150,
  13, 14, 14, 14, 16, 16, 17, 96, 13, 14, 14, 14, 16, 16, 17, 4073, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 48, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 102, 13, 14, 14, 14, 16, 16, 17, 129,
  13, 14, 14, 14, 16, 16, 17, 102, 13, 14, 14, 14, 16, 16, 17, 156, 13, 14, 14, 14, 16, 16, 17, 102,
  13, 14, 14, 14, 16, 16, 17, 129, 13, 14, 14, 14, 16, 16, 17, 102, 13, 14, 14, 14, 16, 16, 17, 4073,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15,
  13, 14, 14, 14, 16, 16, 17, 42, 12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 48,
  12, 12, 12, 12, 15, 15, 15, 15, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 96, 96, 96, 96, 51, 51, 51, 51, 97, 97, 98, 4073,
  40, 41, 41, 41, 43, 43, 44, 96, 41, 41, 41, 41, 44, 50, 44, 150, 43, 43, 44, 52, 43, 43, 44, 96,
  44, 95, 44, 95, 44, 104, 44, 156, 49, 50, 49, 52, 49, 50, 49, 96, 50, 50, 95, 95, 50, 50, 98, 150,
  52, 52, 52, 52, 96, 96, 96, 96, 53, 95, 95, 95, 98, 104, 98, 4073, 39, 39, 39, 39, 42, 42, 42, 42,
  39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 96, 96, 96, 96,
  51, 51, 51, 51, 97, 97, 98, 4073, 40, 41, 41, 41, 43, 43, 44, 96, 41, 41, 41, 41, 44, 50, 44, 150,
  43, 43, 44, 52, 43, 43, 44, 96, 44, 5225, 44, 5225, 44, 5225, 44, 5225, 49, 50, 49, 52, 49, 50, 49, 96,
  50, 50, 98, 150, 50, 50, 98, 150, 52, 52, 52, 52, 96, 96, 96, 96, 53, 5225, 98, 5225, 98, 5225, 98, 4073,
  39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48,
  51, 51, 51, 51, 102, 102, 102, 102, 51, 51, 51, 51, 103, 104, 103, 4073, 40, 41, 41, 41, 43, 43, 44, 102,
  41, 41, 41, 41, 44, 50, 44, 156, 43, 43, 44, 52, 43, 43, 44, 102, 44, 104, 44, 156, 44, 104, 44, 156,
  49, 50, 49, 52, 49, 50, 49, 102, 50, 50, 5241, 5241, 50, 50, 5241, 5241, 52, 52, 52, 52, 102, 102, 102, 102,
  53, 104, 5241, 5241, 104, 104, 5241, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 5243, 5243, 5243, 5243, 51, 51, 51, 51, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_6 : chkL 6 6144 L6_6 = true := by decide +kernel

theorem A6_6 : AllOK 6 0 7168 :=
  allOK_join 6 0 6144 7168 A6_5 (allOK_of 6 6144 7168 L6_6 (by decide +kernel) C6_6)

def L6_7 : List Nat := [
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 4073,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 4073,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 6121,
  13, 14, 14, 14, 16, 16, 17, 6121, 13, 14, 14, 14, 16, 16, 17, 4073, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097, 13, 14, 14, 14, 16, 16, 17, 5097,
  13, 14, 14, 14, 16, 16, 17, 4073, 40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121,
  43, 43, 44, 52, 43, 43, 44, 6121, 44, 95, 44, 95, 44, 97, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121,
  50, 50, 95, 95, 50, 50, 98, 6121, 52, 52, 52, 52, 97, 97, 98, 6121, 53, 95, 95, 95, 97, 97, 98, 4073,
  40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121,
  44, 95, 44, 95, 44, 104, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 95, 95, 50, 50, 98, 6121,
  52, 52, 52, 52, 98, 104, 98, 6121, 53, 95, 95, 95, 98, 104, 98, 4073, 40, 41, 41, 41, 43, 43, 44, 6121,
  41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121, 44, 97, 44, 106, 44, 97, 44, 6121,
  49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 98, 106, 50, 50, 98, 6121, 52, 52, 52, 52, 97, 97, 98, 6121,
  53, 97, 98, 106, 97, 97, 98, 4073, 40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121,
  43, 43, 44, 52, 43, 43, 44, 6121, 44, 5225, 44, 5225, 44, 5225, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121,
  50, 50, 98, 348394, 50, 50, 98, 6121, 52, 52, 52, 52, 98, 348380, 98, 6121, 53, 5225, 98, 5225, 98, 5225, 98, 4073,
  40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121,
  44, 104, 44, 106, 44, 104, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 103, 106, 50, 50, 103, 6121,
  52, 52, 52, 52, 103, 104, 103, 6121, 53, 104, 103, 106, 103, 104, 103, 4073, 40, 41, 41, 41, 43, 43, 44, 6121,
  41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121, 44, 104, 44, 349290, 44, 104, 44, 6121,
  49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 5241, 5241, 50, 50, 5241, 6121, 52, 52, 52, 52, 104, 104, 340190, 6121,
  53, 104, 5241, 5241, 104, 104, 5241, 4073, 40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121,
  43, 43, 44, 52, 43, 43, 44, 6121, 44, 106, 44, 106, 44, 349276, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121,
  50, 50, 106, 106, 50, 50, 341086, 6121, 52, 52, 52, 52, 5243, 5243, 5243, 6121, 53, 106, 106, 106, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_7 : chkL 6 7168 L6_7 = true := by decide +kernel

theorem A6_7 : AllOK 6 0 8192 :=
  allOK_join 6 0 7168 8192 A6_6 (allOK_of 6 7168 8192 L6_7 (by decide +kernel) C6_7)

def L6_8 : List Nat := [
  27, 28, 28, 28, 30, 30, 31, 32, 27, 29, 29, 29, 30, 30, 32, 32, 27, 28, 28, 28, 33, 33, 34, 34,
  27, 29, 29, 29, 33, 33, 35, 38, 27, 28, 28, 28, 30, 30, 31, 32, 27, 29, 29, 29, 30, 30, 32, 32,
  27, 28, 28, 28, 33, 33, 34, 34, 27, 29, 29, 29, 33, 33, 35, 4073, 28, 28, 28, 28, 31, 32, 31, 32,
  29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 38, 35, 38,
  28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34,
  29, 29, 29, 29, 35, 47, 35, 4073, 30, 30, 31, 32, 30, 30, 31, 32, 30, 30, 32, 32, 30, 30, 32, 32,
  33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 42, 33, 33, 35, 42, 30, 30, 31, 32, 30, 30, 31, 32,
  30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 51, 33, 33, 35, 4073,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 110, 35, 110, 35, 114, 35, 119, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 110, 35, 110, 35, 114, 35, 4073, 36, 37, 36, 38, 36, 37, 36, 38,
  36, 38, 36, 38, 36, 38, 36, 38, 36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38,
  45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 48, 45, 47, 45, 48, 45, 46, 45, 46, 45, 46, 45, 46,
  45, 47, 45, 51, 45, 47, 45, 4073, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 110, 110, 47, 47, 113, 113, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 110, 110, 47, 47, 116, 4073,
  39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48,
  51, 51, 51, 51, 114, 114, 115, 115, 51, 51, 51, 51, 114, 114, 116, 4073, 40, 41, 41, 41, 43, 43, 44, 5097,
  41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097, 44, 110, 44, 110, 44, 114, 44, 5097,
  49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 110, 110, 50, 50, 116, 5097, 52, 52, 52, 52, 114, 114, 116, 5097,
  53, 110, 110, 110, 114, 114, 116, 4073, 27, 28, 28, 28, 30, 30, 31, 32, 27, 29, 29, 29, 30, 30, 32, 32,
  27, 28, 28, 28, 33, 33, 34, 34, 27, 29, 29, 29, 33, 33, 35, 38, 27, 28, 28, 28, 30, 30, 31, 32,
  27, 29, 29, 29, 30, 30, 32, 32, 27, 28, 28, 28, 33, 33, 34, 34, 27, 29, 29, 29, 33, 33, 35, 4073,
  28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34,
  29, 29, 29, 29, 35, 38, 35, 38, 28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32,
  28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 47, 35, 4073, 30, 30, 31, 32, 30, 30, 31, 32,
  30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 42, 33, 33, 35, 42,
  30, 30, 31, 32, 30, 30, 31, 32, 30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34,
  33, 33, 35, 51, 33, 33, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 5225, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 4073,
  36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38, 36, 37, 36, 38, 36, 37, 36, 38,
  36, 38, 36, 38, 36, 38, 36, 38, 45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 48, 45, 47, 45, 48,
  45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 51, 45, 47, 45, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 5241, 5241, 47, 47, 5241, 5241, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 5241, 5241, 47, 47, 5241, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 5243, 5243, 5243, 5243, 51, 51, 51, 51, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_8 : chkL 6 8192 L6_8 = true := by decide +kernel

theorem A6_8 : AllOK 6 0 9216 :=
  allOK_join 6 0 8192 9216 A6_7 (allOK_of 6 8192 9216 L6_8 (by decide +kernel) C6_8)

def L6_9 : List Nat := [
  28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34,
  29, 29, 29, 29, 35, 38, 35, 38, 28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32,
  28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 47, 35, 4073, 28, 28, 28, 28, 31, 32, 31, 32,
  29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 38, 35, 38,
  28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34,
  29, 29, 29, 29, 35, 47, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 110, 35, 110, 35, 119, 35, 119, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 110, 35, 110, 35, 128, 35, 4073,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 110, 35, 110, 35, 119, 35, 119, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 110, 35, 110, 35, 128, 35, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 110, 110, 47, 47, 113, 113, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 110, 110, 47, 47, 116, 4073, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 110, 110, 47, 47, 113, 113, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 110, 110, 47, 47, 116, 4073,
  40, 41, 41, 41, 43, 43, 44, 115, 41, 41, 41, 41, 44, 50, 44, 142, 43, 43, 44, 52, 43, 43, 44, 115,
  44, 110, 44, 110, 44, 128, 44, 154, 49, 50, 49, 52, 49, 50, 49, 115, 50, 50, 110, 110, 50, 50, 116, 142,
  52, 52, 52, 52, 115, 115, 115, 115, 53, 110, 110, 110, 116, 128, 116, 4073, 40, 41, 41, 41, 43, 43, 44, 5097,
  41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097, 44, 110, 44, 110, 44, 128, 44, 5097,
  49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 110, 110, 50, 50, 116, 5097, 52, 52, 52, 52, 116, 128, 116, 5097,
  53, 110, 110, 110, 116, 128, 116, 4073, 28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32,
  28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 38, 35, 38, 28, 28, 28, 28, 31, 32, 31, 32,
  29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 47, 35, 4073,
  28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32, 28, 28, 28, 28, 34, 34, 34, 34,
  29, 29, 29, 29, 35, 38, 35, 38, 28, 28, 28, 28, 31, 32, 31, 32, 29, 29, 29, 29, 32, 32, 32, 32,
  28, 28, 28, 28, 34, 34, 34, 34, 29, 29, 29, 29, 35, 47, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 136, 35, 136, 35, 145, 35, 154,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 136, 35, 136, 35, 145, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 5225, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 4073,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 136, 136, 47, 47, 139, 142,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 136, 136, 47, 47, 139, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 5241, 5241, 47, 47, 5241, 5241, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 5241, 5241, 47, 47, 5241, 4073, 40, 41, 41, 41, 43, 43, 44, 142, 41, 41, 41, 41, 44, 50, 44, 142,
  43, 43, 44, 52, 43, 43, 44, 154, 44, 136, 44, 136, 44, 154, 44, 154, 49, 50, 49, 52, 49, 50, 49, 142,
  50, 50, 136, 136, 50, 50, 142, 142, 52, 52, 52, 52, 5243, 5243, 5243, 5243, 53, 136, 136, 136, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_9 : chkL 6 9216 L6_9 = true := by decide +kernel

theorem A6_9 : AllOK 6 0 10240 :=
  allOK_join 6 0 9216 10240 A6_8 (allOK_of 6 9216 10240 L6_9 (by decide +kernel) C6_9)

def L6_10 : List Nat := [
  30, 30, 31, 32, 30, 30, 31, 32, 30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34,
  33, 33, 35, 42, 33, 33, 35, 42, 30, 30, 31, 32, 30, 30, 31, 32, 30, 30, 32, 32, 30, 30, 32, 32,
  33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 51, 33, 33, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 114, 35, 123, 35, 114, 35, 123,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 114, 35, 132, 35, 114, 35, 4073, 30, 30, 31, 32, 30, 30, 31, 32, 30, 30, 32, 32, 30, 30, 32, 32,
  33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 42, 33, 33, 35, 42, 30, 30, 31, 32, 30, 30, 31, 32,
  30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 51, 33, 33, 35, 4073,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 114, 35, 123, 35, 114, 35, 123, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 114, 35, 132, 35, 114, 35, 4073, 39, 39, 39, 39, 42, 42, 42, 42,
  39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 114, 114, 115, 115,
  51, 51, 51, 51, 114, 114, 116, 4073, 40, 41, 41, 41, 43, 43, 44, 113, 41, 41, 41, 41, 44, 50, 44, 113,
  43, 43, 44, 52, 43, 43, 44, 140, 44, 114, 44, 132, 44, 114, 44, 156, 49, 50, 49, 52, 49, 50, 49, 113,
  50, 50, 113, 113, 50, 50, 113, 113, 52, 52, 52, 52, 114, 114, 116, 140, 53, 114, 116, 132, 114, 114, 116, 4073,
  39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48,
  51, 51, 51, 51, 114, 114, 115, 115, 51, 51, 51, 51, 114, 114, 116, 4073, 40, 41, 41, 41, 43, 43, 44, 5097,
  41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097, 44, 114, 44, 132, 44, 114, 44, 5097,
  49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 116, 132, 50, 50, 116, 5097, 52, 52, 52, 52, 114, 114, 116, 5097,
  53, 114, 116, 132, 114, 114, 116, 4073, 30, 30, 31, 32, 30, 30, 31, 32, 30, 30, 32, 32, 30, 30, 32, 32,
  33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 42, 33, 33, 35, 42, 30, 30, 31, 32, 30, 30, 31, 32,
  30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 51, 33, 33, 35, 4073,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 138, 35, 147, 35, 138, 35, 156, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 138, 35, 147, 35, 138, 35, 4073, 30, 30, 31, 32, 30, 30, 31, 32,
  30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34, 33, 33, 35, 42, 33, 33, 35, 42,
  30, 30, 31, 32, 30, 30, 31, 32, 30, 30, 32, 32, 30, 30, 32, 32, 33, 33, 34, 34, 33, 33, 34, 34,
  33, 33, 35, 51, 33, 33, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 5225, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 4073,
  39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48,
  51, 51, 51, 51, 138, 138, 139, 140, 51, 51, 51, 51, 138, 138, 139, 4073, 40, 41, 41, 41, 43, 43, 44, 140,
  41, 41, 41, 41, 44, 50, 44, 156, 43, 43, 44, 52, 43, 43, 44, 140, 44, 138, 44, 156, 44, 138, 44, 156,
  49, 50, 49, 52, 49, 50, 49, 140, 50, 50, 5241, 5241, 50, 50, 5241, 5241, 52, 52, 52, 52, 138, 138, 140, 140,
  53, 138, 5241, 5241, 138, 138, 5241, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 5243, 5243, 5243, 5243, 51, 51, 51, 51, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_10 : chkL 6 10240 L6_10 = true := by decide +kernel

theorem A6_10 : AllOK 6 0 11264 :=
  allOK_join 6 0 10240 11264 A6_9 (allOK_of 6 10240 11264 L6_10 (by decide +kernel) C6_10)

def L6_11 : List Nat := [
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 6249, 35, 6249, 35, 6249, 35, 6249, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 6249, 35, 6249, 35, 6249, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 6249, 35, 6249, 35, 6249, 35, 6249,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 6249, 35, 6249, 35, 6249, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 6249, 35, 6249, 35, 6249, 35, 6249, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 6249, 35, 6249, 35, 6249, 35, 4073,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 6249, 35, 6249, 35, 6249, 35, 6249, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 6249, 35, 6249, 35, 6249, 35, 4073, 40, 41, 41, 41, 43, 43, 44, 113,
  41, 41, 41, 41, 44, 50, 44, 113, 43, 43, 44, 52, 43, 43, 44, 115, 44, 6249, 44, 6249, 44, 6249, 44, 6249,
  49, 50, 49, 52, 49, 50, 49, 113, 50, 50, 113, 113, 50, 50, 113, 113, 52, 52, 52, 52, 115, 115, 115, 115,
  53, 6249, 116, 6249, 116, 6249, 116, 4073, 40, 41, 41, 41, 43, 43, 44, 113, 41, 41, 41, 41, 44, 50, 44, 113,
  43, 43, 44, 52, 43, 43, 44, 140, 44, 6249, 44, 6249, 44, 6249, 44, 6249, 49, 50, 49, 52, 49, 50, 49, 113,
  50, 50, 113, 113, 50, 50, 113, 113, 52, 52, 52, 52, 116, 140, 116, 140, 53, 6249, 116, 6249, 116, 6249, 116, 4073,
  40, 41, 41, 41, 43, 43, 44, 115, 41, 41, 41, 41, 44, 50, 44, 142, 43, 43, 44, 52, 43, 43, 44, 115,
  44, 6249, 44, 6249, 44, 6249, 44, 6249, 49, 50, 49, 52, 49, 50, 49, 115, 50, 50, 116, 142, 50, 50, 116, 142,
  52, 52, 52, 52, 115, 115, 115, 115, 53, 6249, 116, 6249, 116, 6249, 116, 4073, 40, 41, 41, 41, 43, 43, 44, 5097,
  41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097, 44, 6249, 44, 6249, 44, 6249, 44, 5097,
  49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 116, 355562, 50, 50, 116, 5097, 52, 52, 52, 52, 116, 355548, 116, 5097,
  53, 6249, 116, 6249, 116, 6249, 116, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 6249, 35, 6249, 35, 6249, 35, 6249, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 6249, 35, 6249, 35, 6249, 35, 4073,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 6249, 35, 6249, 35, 6249, 35, 6249, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 6249, 35, 6249, 35, 6249, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 6249, 35, 6249, 35, 6249, 35, 6249,
  31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34,
  35, 6249, 35, 6249, 35, 6249, 35, 4073, 31, 32, 31, 32, 31, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 5225, 31, 32, 31, 32, 31, 32, 31, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 35, 5225, 35, 5225, 35, 5225, 35, 4073,
  40, 41, 41, 41, 43, 43, 44, 140, 41, 41, 41, 41, 44, 50, 44, 142, 43, 43, 44, 52, 43, 43, 44, 140,
  44, 6249, 44, 6249, 44, 6249, 44, 6249, 49, 50, 49, 52, 49, 50, 49, 140, 50, 50, 139, 142, 50, 50, 139, 142,
  52, 52, 52, 52, 139, 140, 139, 140, 53, 6249, 139, 6249, 139, 6249, 139, 4073, 40, 41, 41, 41, 43, 43, 44, 140,
  41, 41, 41, 41, 44, 50, 44, 357354, 43, 43, 44, 52, 43, 43, 44, 140, 44, 6249, 44, 6249, 44, 6249, 44, 6249,
  49, 50, 49, 52, 49, 50, 49, 140, 50, 50, 5241, 5241, 50, 50, 5241, 5241, 52, 52, 52, 52, 140, 140, 140, 140,
  53, 6249, 5241, 6249, 339168, 6249, 5241, 4073, 40, 41, 41, 41, 43, 43, 44, 142, 41, 41, 41, 41, 44, 50, 44, 142,
  43, 43, 44, 52, 43, 43, 44, 357340, 44, 6249, 44, 6249, 44, 6249, 44, 6249, 49, 50, 49, 52, 49, 50, 49, 142,
  50, 50, 142, 142, 50, 50, 142, 142, 52, 52, 52, 52, 5243, 5243, 5243, 5243, 53, 6249, 340960, 6249, 5243, 6249, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_11 : chkL 6 11264 L6_11 = true := by decide +kernel

theorem A6_11 : AllOK 6 0 12288 :=
  allOK_join 6 0 11264 12288 A6_10 (allOK_of 6 11264 12288 L6_11 (by decide +kernel) C6_11)

def L6_12 : List Nat := [
  36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38, 36, 37, 36, 38, 36, 37, 36, 38,
  36, 38, 36, 38, 36, 38, 36, 38, 45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 48, 45, 47, 45, 48,
  45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 51, 45, 47, 45, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 126, 129, 47, 47, 126, 129, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 126, 132, 47, 47, 126, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 126, 127, 126, 127, 51, 51, 51, 51, 126, 128, 126, 4073,
  40, 41, 41, 41, 43, 43, 44, 119, 41, 41, 41, 41, 44, 50, 44, 119, 43, 43, 44, 52, 43, 43, 44, 119,
  44, 119, 44, 119, 44, 119, 44, 119, 49, 50, 49, 52, 49, 50, 49, 146, 50, 50, 126, 132, 50, 50, 126, 150,
  52, 52, 52, 52, 126, 128, 126, 146, 53, 128, 126, 132, 126, 128, 126, 4073, 36, 37, 36, 38, 36, 37, 36, 38,
  36, 38, 36, 38, 36, 38, 36, 38, 36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38,
  45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 48, 45, 47, 45, 48, 45, 46, 45, 46, 45, 46, 45, 46,
  45, 47, 45, 51, 45, 47, 45, 4073, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 126, 129, 47, 47, 126, 129, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 126, 132, 47, 47, 126, 4073,
  39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48,
  51, 51, 51, 51, 126, 127, 126, 127, 51, 51, 51, 51, 126, 128, 126, 4073, 40, 41, 41, 41, 43, 43, 44, 5097,
  41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097, 44, 128, 44, 132, 44, 128, 44, 5097,
  49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 126, 132, 50, 50, 126, 5097, 52, 52, 52, 52, 126, 128, 126, 5097,
  53, 128, 126, 132, 126, 128, 126, 4073, 36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38,
  36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38, 45, 46, 45, 46, 45, 46, 45, 46,
  45, 47, 45, 48, 45, 47, 45, 48, 45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 51, 45, 47, 45, 4073,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 144, 147, 47, 47, 144, 150,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 144, 147, 47, 47, 144, 4073, 39, 39, 39, 39, 42, 42, 42, 42,
  39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 144, 145, 144, 146,
  51, 51, 51, 51, 144, 145, 144, 4073, 40, 41, 41, 41, 43, 43, 44, 146, 41, 41, 41, 41, 44, 50, 44, 150,
  43, 43, 44, 52, 43, 43, 44, 146, 44, 5225, 44, 5225, 44, 5225, 44, 5225, 49, 50, 49, 52, 49, 50, 49, 146,
  50, 50, 144, 150, 50, 50, 144, 150, 52, 52, 52, 52, 144, 146, 144, 146, 53, 5225, 144, 5225, 144, 5225, 144, 4073,
  36, 37, 36, 38, 36, 37, 36, 38, 36, 38, 36, 38, 36, 38, 36, 38, 36, 37, 36, 38, 36, 37, 36, 38,
  36, 38, 36, 38, 36, 38, 36, 38, 45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 48, 45, 47, 45, 48,
  45, 46, 45, 46, 45, 46, 45, 46, 45, 47, 45, 51, 45, 47, 45, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 5241, 5241, 47, 47, 5241, 5241, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 5241, 5241, 47, 47, 5241, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 5243, 5243, 5243, 5243, 51, 51, 51, 51, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_12 : chkL 6 12288 L6_12 = true := by decide +kernel

theorem A6_12 : AllOK 6 0 13312 :=
  allOK_join 6 0 12288 13312 A6_11 (allOK_of 6 12288 13312 L6_12 (by decide +kernel) C6_12)

def L6_13 : List Nat := [
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 6265, 6265, 47, 47, 6265, 6265,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 6265, 6265, 47, 47, 6265, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 6265, 6265, 47, 47, 6265, 6265, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 6265, 6265, 47, 47, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 119, 41, 41, 41, 41, 44, 50, 44, 119,
  43, 43, 44, 52, 43, 43, 44, 119, 44, 119, 44, 119, 44, 119, 44, 119, 49, 50, 49, 52, 49, 50, 49, 127,
  50, 50, 6265, 6265, 50, 50, 6265, 6265, 52, 52, 52, 52, 127, 127, 127, 127, 53, 128, 6265, 6265, 128, 128, 6265, 4073,
  40, 41, 41, 41, 43, 43, 44, 119, 41, 41, 41, 41, 44, 50, 44, 119, 43, 43, 44, 52, 43, 43, 44, 119,
  44, 119, 44, 119, 44, 119, 44, 119, 49, 50, 49, 52, 49, 50, 49, 146, 50, 50, 6265, 6265, 50, 50, 6265, 6265,
  52, 52, 52, 52, 128, 128, 146, 146, 53, 128, 6265, 6265, 128, 128, 6265, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 6265, 6265, 47, 47, 6265, 6265, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 6265, 6265, 47, 47, 6265, 4073, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 6265, 6265, 47, 47, 6265, 6265, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 6265, 6265, 47, 47, 6265, 4073,
  40, 41, 41, 41, 43, 43, 44, 127, 41, 41, 41, 41, 44, 50, 44, 154, 43, 43, 44, 52, 43, 43, 44, 127,
  44, 128, 44, 154, 44, 128, 44, 154, 49, 50, 49, 52, 49, 50, 49, 127, 50, 50, 6265, 6265, 50, 50, 6265, 6265,
  52, 52, 52, 52, 127, 127, 127, 127, 53, 128, 6265, 6265, 128, 128, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 5097,
  41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097, 44, 128, 44, 284778, 44, 128, 44, 5097,
  49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 6265, 6265, 50, 50, 6265, 5097, 52, 52, 52, 52, 128, 128, 354526, 5097,
  53, 128, 6265, 6265, 128, 128, 6265, 4073, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 6265, 6265, 47, 47, 6265, 6265, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 6265, 6265, 47, 47, 6265, 4073,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 6265, 6265, 47, 47, 6265, 6265,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 6265, 6265, 47, 47, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 146,
  41, 41, 41, 41, 44, 50, 44, 154, 43, 43, 44, 52, 43, 43, 44, 146, 44, 145, 44, 154, 44, 145, 44, 154,
  49, 50, 49, 52, 49, 50, 49, 146, 50, 50, 6265, 6265, 50, 50, 6265, 6265, 52, 52, 52, 52, 145, 145, 146, 146,
  53, 145, 6265, 6265, 145, 145, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 146, 41, 41, 41, 41, 44, 50, 44, 292842,
  43, 43, 44, 52, 43, 43, 44, 146, 44, 5225, 44, 5225, 44, 5225, 44, 5225, 49, 50, 49, 52, 49, 50, 49, 146,
  50, 50, 6265, 6265, 50, 50, 6265, 6265, 52, 52, 52, 52, 146, 146, 146, 146, 53, 5225, 6265, 5225, 346336, 5225, 6265, 4073,
  37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 6265, 6265, 47, 47, 6265, 6265,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 6265, 6265, 47, 47, 6265, 4073, 37, 37, 38, 38, 37, 37, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 38, 38, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 5241, 5241, 47, 47, 5241, 5241, 46, 46, 46, 46, 46, 46, 46, 46,
  47, 47, 5241, 5241, 47, 47, 5241, 4073, 40, 41, 41, 41, 43, 43, 44, 154, 41, 41, 41, 41, 44, 50, 44, 154,
  43, 43, 44, 52, 43, 43, 44, 154, 44, 154, 44, 154, 44, 154, 44, 154, 49, 50, 49, 52, 49, 50, 49, 357214,
  50, 50, 6265, 6265, 50, 50, 6265, 6265, 52, 52, 52, 52, 5243, 5243, 5243, 5243, 53, 349024, 6265, 6265, 5243, 5243, 6265, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_13 : chkL 6 13312 L6_13 = true := by decide +kernel

theorem A6_13 : AllOK 6 0 14336 :=
  allOK_join 6 0 13312 14336 A6_12 (allOK_of 6 13312 14336 L6_13 (by decide +kernel) C6_13)

def L6_14 : List Nat := [
  39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48,
  51, 51, 51, 51, 6267, 6267, 6267, 6267, 51, 51, 51, 51, 6267, 6267, 6267, 4073, 40, 41, 41, 41, 43, 43, 44, 123,
  41, 41, 41, 41, 44, 50, 44, 123, 43, 43, 44, 52, 43, 43, 44, 123, 44, 123, 44, 123, 44, 123, 44, 123,
  49, 50, 49, 52, 49, 50, 49, 129, 50, 50, 129, 129, 50, 50, 129, 129, 52, 52, 52, 52, 6267, 6267, 6267, 6267,
  53, 132, 132, 132, 6267, 6267, 6267, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 6267, 6267, 6267, 6267, 51, 51, 51, 51, 6267, 6267, 6267, 4073,
  40, 41, 41, 41, 43, 43, 44, 123, 41, 41, 41, 41, 44, 50, 44, 123, 43, 43, 44, 52, 43, 43, 44, 123,
  44, 123, 44, 123, 44, 123, 44, 123, 49, 50, 49, 52, 49, 50, 49, 150, 50, 50, 132, 132, 50, 50, 150, 150,
  52, 52, 52, 52, 6267, 6267, 6267, 6267, 53, 132, 132, 132, 6267, 6267, 6267, 4073, 39, 39, 39, 39, 42, 42, 42, 42,
  39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 6267, 6267, 6267, 6267,
  51, 51, 51, 51, 6267, 6267, 6267, 4073, 40, 41, 41, 41, 43, 43, 44, 129, 41, 41, 41, 41, 44, 50, 44, 129,
  43, 43, 44, 52, 43, 43, 44, 156, 44, 132, 44, 132, 44, 156, 44, 156, 49, 50, 49, 52, 49, 50, 49, 129,
  50, 50, 129, 129, 50, 50, 129, 129, 52, 52, 52, 52, 6267, 6267, 6267, 6267, 53, 132, 132, 132, 6267, 6267, 6267, 4073,
  39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48,
  51, 51, 51, 51, 6267, 6267, 6267, 6267, 51, 51, 51, 51, 6267, 6267, 6267, 4073, 40, 41, 41, 41, 43, 43, 44, 5097,
  41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097, 44, 132, 44, 132, 44, 284764, 44, 5097,
  49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 132, 132, 50, 50, 276574, 5097, 52, 52, 52, 52, 6267, 6267, 6267, 5097,
  53, 132, 132, 132, 6267, 6267, 6267, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 6267, 6267, 6267, 6267, 51, 51, 51, 51, 6267, 6267, 6267, 4073,
  40, 41, 41, 41, 43, 43, 44, 150, 41, 41, 41, 41, 44, 50, 44, 150, 43, 43, 44, 52, 43, 43, 44, 156,
  44, 147, 44, 147, 44, 156, 44, 156, 49, 50, 49, 52, 49, 50, 49, 150, 50, 50, 147, 147, 50, 50, 150, 150,
  52, 52, 52, 52, 6267, 6267, 6267, 6267, 53, 147, 147, 147, 6267, 6267, 6267, 4073, 39, 39, 39, 39, 42, 42, 42, 42,
  39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 6267, 6267, 6267, 6267,
  51, 51, 51, 51, 6267, 6267, 6267, 4073, 40, 41, 41, 41, 43, 43, 44, 150, 41, 41, 41, 41, 44, 50, 44, 150,
  43, 43, 44, 52, 43, 43, 44, 292828, 44, 5225, 44, 5225, 44, 5225, 44, 5225, 49, 50, 49, 52, 49, 50, 49, 150,
  50, 50, 150, 150, 50, 50, 150, 150, 52, 52, 52, 52, 6267, 6267, 6267, 6267, 53, 5225, 276448, 5225, 6267, 5225, 6267, 4073,
  39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48,
  51, 51, 51, 51, 6267, 6267, 6267, 6267, 51, 51, 51, 51, 6267, 6267, 6267, 4073, 40, 41, 41, 41, 43, 43, 44, 156,
  41, 41, 41, 41, 44, 50, 44, 156, 43, 43, 44, 52, 43, 43, 44, 156, 44, 156, 44, 156, 44, 156, 44, 156,
  49, 50, 49, 52, 49, 50, 49, 292702, 50, 50, 5241, 5241, 50, 50, 5241, 5241, 52, 52, 52, 52, 6267, 6267, 6267, 6267,
  53, 284512, 5241, 5241, 6267, 6267, 5241, 4073, 39, 39, 39, 39, 42, 42, 42, 42, 39, 39, 39, 39, 42, 42, 42, 42,
  42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 48, 48, 48, 48, 48, 48,
  48, 48, 48, 48, 48, 48, 48, 48, 51, 51, 51, 51, 5243, 5243, 5243, 5243, 51, 51, 51, 51, 5243, 5243, 5243, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_14 : chkL 6 14336 L6_14 = true := by decide +kernel

theorem A6_14 : AllOK 6 0 15360 :=
  allOK_join 6 0 14336 15360 A6_13 (allOK_of 6 14336 15360 L6_14 (by decide +kernel) C6_14)

def L6_15 : List Nat := [
  40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121,
  44, 6249, 44, 6249, 44, 6249, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 6265, 6265, 50, 50, 6265, 6121,
  52, 52, 52, 52, 6267, 6267, 6267, 6121, 53, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 6121,
  41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121, 44, 6249, 44, 6249, 44, 6249, 44, 6121,
  49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 6265, 6265, 50, 50, 6265, 6121, 52, 52, 52, 52, 6267, 6267, 6267, 6121,
  53, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121,
  43, 43, 44, 52, 43, 43, 44, 6121, 44, 6249, 44, 6249, 44, 6249, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121,
  50, 50, 6265, 6265, 50, 50, 6265, 6121, 52, 52, 52, 52, 6267, 6267, 6267, 6121, 53, 6249, 6265, 6249, 6267, 6249, 6265, 4073,
  40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121,
  44, 6249, 44, 6249, 44, 6249, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 6265, 6265, 50, 50, 6265, 6121,
  52, 52, 52, 52, 6267, 6267, 6267, 6121, 53, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 6121,
  41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121, 44, 6249, 44, 6249, 44, 6249, 44, 6121,
  49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 6265, 6265, 50, 50, 6265, 6121, 52, 52, 52, 52, 6267, 6267, 6267, 6121,
  53, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121,
  43, 43, 44, 52, 43, 43, 44, 6121, 44, 6249, 44, 6249, 44, 6249, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121,
  50, 50, 6265, 6265, 50, 50, 6265, 6121, 52, 52, 52, 52, 6267, 6267, 6267, 6121, 53, 6249, 6265, 6249, 6267, 6249, 6265, 4073,
  40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121,
  44, 6249, 44, 6249, 44, 6249, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 6265, 6265, 50, 50, 6265, 6121,
  52, 52, 52, 52, 6267, 6267, 6267, 6121, 53, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 5097,
  41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097, 44, 6249, 44, 6249, 44, 6249, 44, 5097,
  49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 6265, 6265, 50, 50, 6265, 5097, 52, 52, 52, 52, 6267, 6267, 6267, 5097,
  53, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121,
  43, 43, 44, 52, 43, 43, 44, 6121, 44, 6249, 44, 6249, 44, 6249, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121,
  50, 50, 6265, 6265, 50, 50, 6265, 6121, 52, 52, 52, 52, 6267, 6267, 6267, 6121, 53, 6249, 6265, 6249, 6267, 6249, 6265, 4073,
  40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121,
  44, 6249, 44, 6249, 44, 6249, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 6265, 6265, 50, 50, 6265, 6121,
  52, 52, 52, 52, 6267, 6267, 6267, 6121, 53, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 6121,
  41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121, 44, 6249, 44, 6249, 44, 6249, 44, 6121,
  49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 6265, 6265, 50, 50, 6265, 6121, 52, 52, 52, 52, 6267, 6267, 6267, 6121,
  53, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121,
  43, 43, 44, 52, 43, 43, 44, 6121, 44, 5225, 44, 5225, 44, 5225, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121,
  50, 50, 6265, 6265, 50, 50, 6265, 6121, 52, 52, 52, 52, 6267, 6267, 6267, 6121, 53, 5225, 6265, 5225, 6267, 5225, 6265, 4073,
  40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121,
  44, 6249, 44, 6249, 44, 6249, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 6265, 6265, 50, 50, 6265, 6121,
  52, 52, 52, 52, 6267, 6267, 6267, 6121, 53, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 40, 41, 41, 41, 43, 43, 44, 6121,
  41, 41, 41, 41, 44, 50, 44, 6121, 43, 43, 44, 52, 43, 43, 44, 6121, 44, 6249, 44, 6249, 44, 6249, 44, 6121,
  49, 50, 49, 52, 49, 50, 49, 6121, 50, 50, 5241, 5241, 50, 50, 5241, 6121, 52, 52, 52, 52, 6267, 6267, 6267, 6121,
  53, 6249, 5241, 6249, 6267, 6249, 5241, 4073, 40, 41, 41, 41, 43, 43, 44, 6121, 41, 41, 41, 41, 44, 50, 44, 6121,
  43, 43, 44, 52, 43, 43, 44, 6121, 44, 6249, 44, 6249, 44, 6249, 44, 6121, 49, 50, 49, 52, 49, 50, 49, 6121,
  50, 50, 6265, 6265, 50, 50, 6265, 6121, 52, 52, 52, 52, 5243, 5243, 5243, 6121, 53, 6249, 6265, 6249, 5243, 6249, 6265, 4073,
  40, 41, 41, 41, 43, 43, 44, 5097, 41, 41, 41, 41, 44, 50, 44, 5097, 43, 43, 44, 52, 43, 43, 44, 5097,
  44, 5225, 44, 5225, 44, 5225, 44, 5097, 49, 50, 49, 52, 49, 50, 49, 5097, 50, 50, 5241, 5241, 50, 50, 5241, 5097,
  52, 52, 52, 52, 5243, 5243, 5243, 5097, 53, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_15 : chkL 6 15360 L6_15 = true := by decide +kernel

theorem A6_15 : AllOK 6 0 16384 :=
  allOK_join 6 0 15360 16384 A6_14 (allOK_of 6 15360 16384 L6_15 (by decide +kernel) C6_15)

def L6_16 : List Nat := [
  81, 82, 82, 82, 84, 84, 85, 86, 82, 82, 82, 82, 85, 86, 85, 86, 84, 84, 85, 86, 84, 84, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 90, 91, 90, 92, 90, 91, 90, 92, 91, 91, 92, 92, 91, 91, 92, 92,
  93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 4073, 81, 83, 83, 83, 84, 84, 86, 86,
  83, 83, 83, 83, 86, 86, 86, 86, 84, 84, 86, 86, 84, 84, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  90, 92, 90, 92, 90, 92, 90, 92, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 96, 96, 96, 96,
  95, 95, 95, 95, 98, 104, 98, 4073, 81, 82, 82, 82, 87, 87, 88, 88, 82, 82, 82, 82, 88, 88, 88, 88,
  87, 87, 88, 88, 87, 87, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 90, 91, 90, 92, 90, 91, 90, 92,
  91, 91, 92, 92, 91, 91, 92, 92, 96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 98, 106, 97, 97, 98, 4073,
  81, 83, 83, 83, 87, 87, 89, 92, 83, 83, 83, 83, 89, 92, 89, 92, 87, 87, 89, 96, 87, 87, 89, 96,
  89, 110, 89, 110, 89, 114, 89, 119, 90, 92, 90, 92, 90, 92, 90, 92, 92, 92, 92, 92, 92, 92, 92, 92,
  96, 96, 96, 96, 96, 96, 96, 96, 98, 110, 98, 110, 98, 114, 98, 4073, 81, 82, 82, 82, 84, 84, 85, 86,
  82, 82, 82, 82, 85, 86, 85, 86, 84, 84, 85, 86, 84, 84, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86,
  99, 100, 99, 100, 99, 100, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100, 102, 102, 102, 102, 102, 102, 102, 102,
  103, 104, 103, 106, 103, 104, 103, 4073, 81, 83, 83, 83, 84, 84, 86, 86, 83, 83, 83, 83, 86, 86, 86, 86,
  84, 84, 86, 86, 84, 84, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 99, 101, 99, 102, 99, 101, 99, 102,
  101, 101, 110, 110, 101, 101, 113, 113, 102, 102, 102, 102, 102, 102, 102, 102, 104, 104, 110, 110, 104, 104, 116, 4073,
  81, 82, 82, 82, 87, 87, 88, 88, 82, 82, 82, 82, 88, 88, 88, 88, 87, 87, 88, 88, 87, 87, 88, 88,
  88, 88, 88, 88, 88, 88, 88, 88, 99, 100, 99, 100, 99, 100, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100,
  105, 105, 105, 105, 114, 114, 115, 115, 106, 106, 106, 106, 114, 114, 116, 4073, 81, 83, 83, 83, 87, 87, 89, 5097,
  83, 83, 83, 83, 89, 101, 89, 5097, 87, 87, 89, 105, 87, 87, 89, 5097, 89, 110, 89, 110, 89, 114, 89, 5097,
  99, 101, 99, 105, 99, 101, 99, 5097, 101, 101, 110, 110, 101, 101, 116, 5097, 105, 105, 105, 105, 114, 114, 116, 5097,
  107, 110, 110, 110, 114, 114, 116, 4073, 81, 82, 82, 82, 84, 84, 85, 86, 82, 82, 82, 82, 85, 86, 85, 86,
  84, 84, 85, 86, 84, 84, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 90, 91, 90, 92, 90, 91, 90, 92,
  91, 91, 92, 92, 91, 91, 92, 92, 93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 4073,
  81, 83, 83, 83, 84, 84, 86, 86, 83, 83, 83, 83, 86, 86, 86, 86, 84, 84, 86, 86, 84, 84, 86, 86,
  86, 86, 86, 86, 86, 86, 86, 86, 90, 92, 90, 92, 90, 92, 90, 92, 92, 92, 92, 92, 92, 92, 92, 92,
  93, 93, 93, 93, 96, 96, 96, 96, 95, 95, 95, 95, 98, 104, 98, 4073, 81, 82, 82, 82, 87, 87, 88, 88,
  82, 82, 82, 82, 88, 88, 88, 88, 87, 87, 88, 88, 87, 87, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88,
  90, 91, 90, 92, 90, 91, 90, 92, 91, 91, 92, 92, 91, 91, 92, 92, 96, 96, 96, 96, 96, 96, 96, 96,
  97, 97, 98, 106, 97, 97, 98, 4073, 81, 83, 83, 83, 87, 87, 89, 92, 83, 83, 83, 83, 89, 92, 89, 92,
  87, 87, 89, 96, 87, 87, 89, 96, 89, 5225, 89, 5225, 89, 5225, 89, 5225, 90, 92, 90, 92, 90, 92, 90, 92,
  92, 92, 92, 92, 92, 92, 92, 92, 96, 96, 96, 96, 96, 96, 96, 96, 98, 5225, 98, 5225, 98, 5225, 98, 4073,
  81, 82, 82, 82, 84, 84, 85, 86, 82, 82, 82, 82, 85, 86, 85, 86, 84, 84, 85, 86, 84, 84, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 99, 100, 99, 100, 99, 100, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100,
  102, 102, 102, 102, 102, 102, 102, 102, 103, 104, 103, 106, 103, 104, 103, 4073, 81, 83, 83, 83, 84, 84, 86, 86,
  83, 83, 83, 83, 86, 86, 86, 86, 84, 84, 86, 86, 84, 84, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  99, 101, 99, 102, 99, 101, 99, 102, 101, 101, 5241, 5241, 101, 101, 5241, 5241, 102, 102, 102, 102, 102, 102, 102, 102,
  104, 104, 5241, 5241, 104, 104, 5241, 4073, 81, 82, 82, 82, 87, 87, 88, 88, 82, 82, 82, 82, 88, 88, 88, 88,
  87, 87, 88, 88, 87, 87, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 99, 100, 99, 100, 99, 100, 99, 100,
  100, 100, 100, 100, 100, 100, 100, 100, 105, 105, 105, 105, 5243, 5243, 5243, 5243, 106, 106, 106, 106, 5243, 5243, 5243, 4073,
  81, 83, 83, 83, 87, 87, 89, 5097, 83, 83, 83, 83, 89, 101, 89, 5097, 87, 87, 89, 105, 87, 87, 89, 5097,
  89, 5225, 89, 5225, 89, 5225, 89, 5097, 99, 101, 99, 105, 99, 101, 99, 5097, 101, 101, 5241, 5241, 101, 101, 5241, 5097,
  105, 105, 105, 105, 5243, 5243, 5243, 5097, 107, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_16 : chkL 6 16384 L6_16 = true := by decide +kernel

theorem A6_16 : AllOK 6 0 17408 :=
  allOK_join 6 0 16384 17408 A6_15 (allOK_of 6 16384 17408 L6_16 (by decide +kernel) C6_16)

def L6_17 : List Nat := [
  82, 82, 82, 82, 85, 86, 85, 86, 82, 82, 82, 82, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92,
  94, 95, 95, 95, 97, 97, 98, 115, 94, 95, 95, 95, 97, 97, 98, 4073, 83, 83, 83, 83, 86, 86, 86, 86,
  83, 83, 83, 83, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 95, 95, 95, 95, 98, 104, 98, 140,
  95, 95, 95, 95, 98, 104, 98, 4073, 82, 82, 82, 82, 88, 88, 88, 88, 82, 82, 82, 82, 88, 88, 88, 88,
  88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 91, 91, 92, 92, 91, 91, 92, 92,
  91, 91, 92, 92, 91, 91, 92, 92, 97, 97, 98, 106, 97, 97, 98, 115, 97, 97, 98, 106, 97, 97, 98, 4073,
  83, 83, 83, 83, 89, 92, 89, 92, 83, 83, 83, 83, 89, 92, 89, 92, 89, 110, 89, 110, 89, 119, 89, 119,
  89, 110, 89, 110, 89, 119, 89, 119, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92,
  98, 110, 98, 110, 98, 128, 98, 146, 98, 110, 98, 110, 98, 128, 98, 4073, 82, 82, 82, 82, 85, 86, 85, 86,
  82, 82, 82, 82, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86,
  100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 103, 104, 103, 106, 103, 104, 103, 115,
  103, 104, 103, 106, 103, 104, 103, 4073, 83, 83, 83, 83, 86, 86, 86, 86, 83, 83, 83, 83, 86, 86, 86, 86,
  86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 101, 101, 110, 110, 101, 101, 113, 113,
  101, 101, 110, 110, 101, 101, 113, 113, 104, 104, 110, 110, 104, 104, 116, 140, 104, 104, 110, 110, 104, 104, 116, 4073,
  82, 82, 82, 82, 88, 88, 88, 88, 82, 82, 82, 82, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88,
  88, 88, 88, 88, 88, 88, 88, 88, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
  106, 106, 106, 106, 115, 115, 115, 115, 106, 106, 106, 106, 116, 128, 116, 4073, 83, 83, 83, 83, 89, 101, 89, 5097,
  83, 83, 83, 83, 89, 101, 89, 5097, 89, 110, 89, 110, 89, 128, 89, 5097, 89, 110, 89, 110, 89, 128, 89, 5097,
  101, 101, 110, 110, 101, 101, 116, 5097, 101, 101, 110, 110, 101, 101, 116, 5097, 107, 110, 110, 110, 116, 128, 116, 5097,
  107, 110, 110, 110, 116, 128, 116, 4073, 82, 82, 82, 82, 85, 86, 85, 86, 82, 82, 82, 82, 85, 86, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 91, 91, 92, 92, 91, 91, 92, 92,
  91, 91, 92, 92, 91, 91, 92, 92, 94, 95, 95, 95, 97, 97, 98, 140, 94, 95, 95, 95, 97, 97, 98, 4073,
  83, 83, 83, 83, 86, 86, 86, 86, 83, 83, 83, 83, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  86, 86, 86, 86, 86, 86, 86, 86, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92,
  95, 95, 95, 95, 98, 104, 98, 140, 95, 95, 95, 95, 98, 104, 98, 4073, 82, 82, 82, 82, 88, 88, 88, 88,
  82, 82, 82, 82, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88,
  91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92, 97, 97, 98, 106, 97, 97, 98, 146,
  97, 97, 98, 106, 97, 97, 98, 4073, 83, 83, 83, 83, 89, 92, 89, 92, 83, 83, 83, 83, 89, 92, 89, 92,
  89, 137, 89, 137, 89, 146, 89, 146, 89, 5225, 89, 5225, 89, 5225, 89, 5225, 92, 92, 92, 92, 92, 92, 92, 92,
  92, 92, 92, 92, 92, 92, 92, 92, 98, 137, 98, 137, 98, 146, 98, 146, 98, 5225, 98, 5225, 98, 5225, 98, 4073,
  82, 82, 82, 82, 85, 86, 85, 86, 82, 82, 82, 82, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
  103, 104, 103, 106, 103, 104, 103, 140, 103, 104, 103, 106, 103, 104, 103, 4073, 83, 83, 83, 83, 86, 86, 86, 86,
  83, 83, 83, 83, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  101, 101, 137, 137, 101, 101, 140, 140, 101, 101, 5241, 5241, 101, 101, 5241, 5241, 104, 104, 137, 137, 104, 104, 140, 140,
  104, 104, 5241, 5241, 104, 104, 5241, 4073, 82, 82, 82, 82, 88, 88, 88, 88, 82, 82, 82, 82, 88, 88, 88, 88,
  88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 100, 100, 100, 100, 100, 100, 100, 100,
  100, 100, 100, 100, 100, 100, 100, 100, 106, 106, 106, 106, 5243, 5243, 5243, 5243, 106, 106, 106, 106, 5243, 5243, 5243, 4073,
  83, 83, 83, 83, 89, 101, 89, 5097, 83, 83, 83, 83, 89, 101, 89, 5097, 89, 137, 89, 137, 89, 155, 89, 5097,
  89, 5225, 89, 5225, 89, 5225, 89, 5097, 101, 101, 137, 137, 101, 101, 143, 5097, 101, 101, 5241, 5241, 101, 101, 5241, 5097,
  107, 137, 137, 137, 5243, 5243, 5243, 5097, 107, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_17 : chkL 6 17408 L6_17 = true := by decide +kernel

theorem A6_17 : AllOK 6 0 18432 :=
  allOK_join 6 0 17408 18432 A6_16 (allOK_of 6 17408 18432 L6_17 (by decide +kernel) C6_17)

def L6_18 : List Nat := [
  84, 84, 85, 86, 84, 84, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 84, 84, 85, 86, 84, 84, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 113,
  93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 4073, 84, 84, 86, 86, 84, 84, 86, 86,
  86, 86, 86, 86, 86, 86, 86, 86, 84, 84, 86, 86, 84, 84, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  93, 93, 93, 93, 96, 96, 96, 96, 95, 95, 95, 95, 98, 104, 98, 113, 93, 93, 93, 93, 96, 96, 96, 96,
  95, 95, 95, 95, 98, 104, 98, 4073, 87, 87, 88, 88, 87, 87, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88,
  87, 87, 88, 88, 87, 87, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 96, 96, 96, 96, 96, 96, 96, 96,
  97, 97, 98, 106, 97, 97, 98, 142, 96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 98, 106, 97, 97, 98, 4073,
  87, 87, 89, 96, 87, 87, 89, 96, 89, 114, 89, 123, 89, 114, 89, 123, 87, 87, 89, 96, 87, 87, 89, 96,
  89, 114, 89, 123, 89, 114, 89, 123, 96, 96, 96, 96, 96, 96, 96, 96, 98, 114, 98, 132, 98, 114, 98, 150,
  96, 96, 96, 96, 96, 96, 96, 96, 98, 114, 98, 132, 98, 114, 98, 4073, 84, 84, 85, 86, 84, 84, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 84, 84, 85, 86, 84, 84, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86,
  102, 102, 102, 102, 102, 102, 102, 102, 103, 104, 103, 106, 103, 104, 103, 113, 102, 102, 102, 102, 102, 102, 102, 102,
  103, 104, 103, 106, 103, 104, 103, 4073, 84, 84, 86, 86, 84, 84, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  84, 84, 86, 86, 84, 84, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 102, 102, 102, 102, 102, 102, 102, 102,
  104, 104, 113, 113, 104, 104, 113, 113, 102, 102, 102, 102, 102, 102, 102, 102, 104, 104, 116, 132, 104, 104, 116, 4073,
  87, 87, 88, 88, 87, 87, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 87, 87, 88, 88, 87, 87, 88, 88,
  88, 88, 88, 88, 88, 88, 88, 88, 105, 105, 105, 105, 114, 114, 115, 115, 106, 106, 106, 106, 114, 114, 116, 142,
  105, 105, 105, 105, 114, 114, 115, 115, 106, 106, 106, 106, 114, 114, 116, 4073, 87, 87, 89, 105, 87, 87, 89, 5097,
  89, 114, 89, 132, 89, 114, 89, 5097, 87, 87, 89, 105, 87, 87, 89, 5097, 89, 114, 89, 132, 89, 114, 89, 5097,
  105, 105, 105, 105, 114, 114, 116, 5097, 107, 114, 116, 132, 114, 114, 116, 5097, 105, 105, 105, 105, 114, 114, 116, 5097,
  107, 114, 116, 132, 114, 114, 116, 4073, 84, 84, 85, 86, 84, 84, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86,
  84, 84, 85, 86, 84, 84, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 93, 93, 93, 93, 96, 96, 96, 96,
  94, 95, 95, 95, 97, 97, 98, 142, 93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 4073,
  84, 84, 86, 86, 84, 84, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 84, 84, 86, 86, 84, 84, 86, 86,
  86, 86, 86, 86, 86, 86, 86, 86, 93, 93, 93, 93, 96, 96, 96, 96, 95, 95, 95, 95, 98, 104, 98, 150,
  93, 93, 93, 93, 96, 96, 96, 96, 95, 95, 95, 95, 98, 104, 98, 4073, 87, 87, 88, 88, 87, 87, 88, 88,
  88, 88, 88, 88, 88, 88, 88, 88, 87, 87, 88, 88, 87, 87, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88,
  96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 98, 106, 97, 97, 98, 142, 96, 96, 96, 96, 96, 96, 96, 96,
  97, 97, 98, 106, 97, 97, 98, 4073, 87, 87, 89, 96, 87, 87, 89, 96, 89, 141, 89, 150, 89, 141, 89, 150,
  87, 87, 89, 96, 87, 87, 89, 96, 89, 5225, 89, 5225, 89, 5225, 89, 5225, 96, 96, 96, 96, 96, 96, 96, 96,
  98, 141, 98, 150, 98, 141, 98, 150, 96, 96, 96, 96, 96, 96, 96, 96, 98, 5225, 98, 5225, 98, 5225, 98, 4073,
  84, 84, 85, 86, 84, 84, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 84, 84, 85, 86, 84, 84, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 102, 102, 102, 102, 102, 102, 102, 102, 103, 104, 103, 106, 103, 104, 103, 142,
  102, 102, 102, 102, 102, 102, 102, 102, 103, 104, 103, 106, 103, 104, 103, 4073, 84, 84, 86, 86, 84, 84, 86, 86,
  86, 86, 86, 86, 86, 86, 86, 86, 84, 84, 86, 86, 84, 84, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  102, 102, 102, 102, 102, 102, 102, 102, 104, 104, 5241, 5241, 104, 104, 5241, 5241, 102, 102, 102, 102, 102, 102, 102, 102,
  104, 104, 5241, 5241, 104, 104, 5241, 4073, 87, 87, 88, 88, 87, 87, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88,
  87, 87, 88, 88, 87, 87, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 105, 105, 105, 105, 141, 141, 142, 142,
  106, 106, 106, 106, 141, 141, 142, 142, 105, 105, 105, 105, 5243, 5243, 5243, 5243, 106, 106, 106, 106, 5243, 5243, 5243, 4073,
  87, 87, 89, 105, 87, 87, 89, 5097, 89, 141, 89, 159, 89, 141, 89, 5097, 87, 87, 89, 105, 87, 87, 89, 5097,
  89, 5225, 89, 5225, 89, 5225, 89, 5097, 105, 105, 105, 105, 141, 141, 143, 5097, 107, 141, 5241, 5241, 141, 141, 5241, 5097,
  105, 105, 105, 105, 5243, 5243, 5243, 5097, 107, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_18 : chkL 6 18432 L6_18 = true := by decide +kernel

theorem A6_18 : AllOK 6 0 19456 :=
  allOK_join 6 0 18432 19456 A6_17 (allOK_of 6 18432 19456 L6_18 (by decide +kernel) C6_18)

def L6_19 : List Nat := [
  85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 94, 95, 95, 95, 97, 97, 98, 113, 94, 95, 95, 95, 97, 97, 98, 113,
  94, 95, 95, 95, 97, 97, 98, 115, 94, 95, 95, 95, 97, 97, 98, 4073, 86, 86, 86, 86, 86, 86, 86, 86,
  86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  95, 95, 95, 95, 98, 104, 98, 113, 95, 95, 95, 95, 98, 104, 98, 113, 95, 95, 95, 95, 98, 104, 98, 140,
  95, 95, 95, 95, 98, 104, 98, 4073, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88,
  88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 97, 97, 98, 106, 97, 97, 98, 115,
  97, 97, 98, 106, 97, 97, 98, 142, 97, 97, 98, 106, 97, 97, 98, 115, 97, 97, 98, 106, 97, 97, 98, 4073,
  89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377,
  89, 6377, 89, 6377, 89, 6377, 89, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377,
  98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 4073, 85, 86, 85, 86, 85, 86, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86,
  103, 104, 103, 106, 103, 104, 103, 113, 103, 104, 103, 106, 103, 104, 103, 113, 103, 104, 103, 106, 103, 104, 103, 115,
  103, 104, 103, 106, 103, 104, 103, 4073, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 104, 104, 113, 113, 104, 104, 113, 113,
  104, 104, 113, 113, 104, 104, 113, 113, 104, 104, 116, 140, 104, 104, 116, 140, 104, 104, 116, 363626, 104, 104, 116, 4073,
  88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88,
  88, 88, 88, 88, 88, 88, 88, 88, 106, 106, 106, 106, 115, 115, 115, 115, 106, 106, 106, 106, 116, 142, 116, 142,
  106, 106, 106, 106, 115, 115, 115, 115, 106, 106, 106, 106, 116, 363612, 116, 4073, 89, 6377, 89, 6377, 89, 6377, 89, 5097,
  89, 6377, 89, 6377, 89, 6377, 89, 5097, 89, 6377, 89, 6377, 89, 6377, 89, 5097, 89, 6377, 89, 6377, 89, 6377, 89, 5097,
  107, 6377, 116, 6377, 116, 6377, 116, 5097, 107, 6377, 116, 6377, 116, 6377, 116, 5097, 107, 6377, 116, 6377, 116, 6377, 116, 5097,
  107, 6377, 116, 6377, 116, 6377, 116, 4073, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 94, 95, 95, 95, 97, 97, 98, 140,
  94, 95, 95, 95, 97, 97, 98, 142, 94, 95, 95, 95, 97, 97, 98, 140, 94, 95, 95, 95, 97, 97, 98, 4073,
  86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  86, 86, 86, 86, 86, 86, 86, 86, 95, 95, 95, 95, 98, 104, 98, 140, 95, 95, 95, 95, 98, 104, 98, 364522,
  95, 95, 95, 95, 98, 104, 98, 140, 95, 95, 95, 95, 98, 104, 98, 4073, 88, 88, 88, 88, 88, 88, 88, 88,
  88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88,
  97, 97, 98, 106, 97, 97, 98, 142, 97, 97, 98, 106, 97, 97, 98, 142, 97, 97, 98, 106, 97, 97, 98, 364508,
  97, 97, 98, 106, 97, 97, 98, 4073, 89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 6377,
  89, 6377, 89, 6377, 89, 6377, 89, 6377, 89, 5225, 89, 5225, 89, 5225, 89, 5225, 98, 6377, 98, 6377, 98, 6377, 98, 6377,
  98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 6377, 98, 5225, 98, 5225, 98, 5225, 98, 4073,
  85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86, 85, 86,
  85, 86, 85, 86, 85, 86, 85, 86, 103, 104, 103, 106, 103, 104, 103, 140, 103, 104, 103, 106, 103, 104, 103, 142,
  103, 104, 103, 106, 103, 104, 103, 140, 103, 104, 103, 106, 103, 104, 103, 4073, 86, 86, 86, 86, 86, 86, 86, 86,
  86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86,
  104, 104, 140, 140, 104, 104, 140, 140, 104, 104, 5241, 5241, 104, 104, 5241, 5241, 104, 104, 140, 140, 104, 104, 140, 140,
  104, 104, 5241, 5241, 104, 104, 5241, 4073, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88,
  88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 106, 106, 106, 106, 142, 142, 142, 142,
  106, 106, 106, 106, 142, 142, 142, 142, 106, 106, 106, 106, 5243, 5243, 5243, 5243, 106, 106, 106, 106, 5243, 5243, 5243, 4073,
  89, 6377, 89, 6377, 89, 6377, 89, 5097, 89, 6377, 89, 6377, 89, 6377, 89, 5097, 89, 6377, 89, 6377, 89, 6377, 89, 5097,
  89, 5225, 89, 5225, 89, 5225, 89, 5097, 107, 6377, 143, 6377, 143, 6377, 143, 5097, 107, 6377, 5241, 6377, 339042, 6377, 5241, 5097,
  107, 6377, 339938, 6377, 5243, 6377, 5243, 5097, 107, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_19 : chkL 6 19456 L6_19 = true := by decide +kernel

theorem A6_19 : AllOK 6 0 20480 :=
  allOK_join 6 0 19456 20480 A6_18 (allOK_of 6 19456 20480 L6_19 (by decide +kernel) C6_19)

def L6_20 : List Nat := [
  90, 91, 90, 92, 90, 91, 90, 92, 91, 91, 92, 92, 91, 91, 92, 92, 93, 93, 93, 93, 96, 96, 96, 96,
  94, 95, 95, 95, 97, 97, 98, 119, 90, 91, 90, 92, 90, 91, 90, 92, 91, 91, 92, 92, 91, 91, 92, 92,
  93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 4073, 90, 92, 90, 92, 90, 92, 90, 92,
  92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 96, 96, 96, 96, 95, 95, 95, 95, 98, 104, 98, 119,
  90, 92, 90, 92, 90, 92, 90, 92, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 96, 96, 96, 96,
  95, 95, 95, 95, 98, 104, 98, 4073, 90, 91, 90, 92, 90, 91, 90, 92, 91, 91, 92, 92, 91, 91, 92, 92,
  96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 98, 106, 97, 97, 98, 119, 90, 91, 90, 92, 90, 91, 90, 92,
  91, 91, 92, 92, 91, 91, 92, 92, 96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 98, 106, 97, 97, 98, 4073,
  90, 92, 90, 92, 90, 92, 90, 92, 92, 92, 92, 92, 92, 92, 92, 92, 96, 96, 96, 96, 96, 96, 96, 96,
  98, 119, 98, 119, 98, 119, 98, 119, 90, 92, 90, 92, 90, 92, 90, 92, 92, 92, 92, 92, 92, 92, 92, 92,
  96, 96, 96, 96, 96, 96, 96, 96, 98, 128, 98, 132, 98, 128, 98, 4073, 99, 100, 99, 100, 99, 100, 99, 100,
  100, 100, 100, 100, 100, 100, 100, 100, 102, 102, 102, 102, 102, 102, 102, 102, 103, 104, 103, 106, 103, 104, 103, 154,
  99, 100, 99, 100, 99, 100, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100, 102, 102, 102, 102, 102, 102, 102, 102,
  103, 104, 103, 106, 103, 104, 103, 4073, 99, 101, 99, 102, 99, 101, 99, 102, 101, 101, 126, 129, 101, 101, 126, 129,
  102, 102, 102, 102, 102, 102, 102, 102, 104, 104, 126, 132, 104, 104, 126, 156, 99, 101, 99, 102, 99, 101, 99, 102,
  101, 101, 126, 129, 101, 101, 126, 129, 102, 102, 102, 102, 102, 102, 102, 102, 104, 104, 126, 132, 104, 104, 126, 4073,
  99, 100, 99, 100, 99, 100, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100, 105, 105, 105, 105, 126, 127, 126, 127,
  106, 106, 106, 106, 126, 128, 126, 154, 99, 100, 99, 100, 99, 100, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100,
  105, 105, 105, 105, 126, 127, 126, 127, 106, 106, 106, 106, 126, 128, 126, 4073, 99, 101, 99, 105, 99, 101, 99, 5097,
  101, 101, 126, 132, 101, 101, 126, 5097, 105, 105, 105, 105, 126, 128, 126, 5097, 107, 128, 126, 132, 126, 128, 126, 5097,
  99, 101, 99, 105, 99, 101, 99, 5097, 101, 101, 126, 132, 101, 101, 126, 5097, 105, 105, 105, 105, 126, 128, 126, 5097,
  107, 128, 126, 132, 126, 128, 126, 4073, 90, 91, 90, 92, 90, 91, 90, 92, 91, 91, 92, 92, 91, 91, 92, 92,
  93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 154, 90, 91, 90, 92, 90, 91, 90, 92,
  91, 91, 92, 92, 91, 91, 92, 92, 93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 4073,
  90, 92, 90, 92, 90, 92, 90, 92, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 96, 96, 96, 96,
  95, 95, 95, 95, 98, 104, 98, 156, 90, 92, 90, 92, 90, 92, 90, 92, 92, 92, 92, 92, 92, 92, 92, 92,
  93, 93, 93, 93, 96, 96, 96, 96, 95, 95, 95, 95, 98, 104, 98, 4073, 90, 91, 90, 92, 90, 91, 90, 92,
  91, 91, 92, 92, 91, 91, 92, 92, 96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 98, 106, 97, 97, 98, 154,
  90, 91, 90, 92, 90, 91, 90, 92, 91, 91, 92, 92, 91, 91, 92, 92, 96, 96, 96, 96, 96, 96, 96, 96,
  97, 97, 98, 106, 97, 97, 98, 4073, 90, 92, 90, 92, 90, 92, 90, 92, 92, 92, 92, 92, 92, 92, 92, 92,
  96, 96, 96, 96, 96, 96, 96, 96, 98, 5225, 98, 5225, 98, 5225, 98, 5225, 90, 92, 90, 92, 90, 92, 90, 92,
  92, 92, 92, 92, 92, 92, 92, 92, 96, 96, 96, 96, 96, 96, 96, 96, 98, 5225, 98, 5225, 98, 5225, 98, 4073,
  99, 100, 99, 100, 99, 100, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100, 102, 102, 102, 102, 102, 102, 102, 102,
  103, 104, 103, 106, 103, 104, 103, 154, 99, 100, 99, 100, 99, 100, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100,
  102, 102, 102, 102, 102, 102, 102, 102, 103, 104, 103, 106, 103, 104, 103, 4073, 99, 101, 99, 102, 99, 101, 99, 102,
  101, 101, 153, 156, 101, 101, 153, 156, 102, 102, 102, 102, 102, 102, 102, 102, 104, 104, 153, 156, 104, 104, 153, 156,
  99, 101, 99, 102, 99, 101, 99, 102, 101, 101, 5241, 5241, 101, 101, 5241, 5241, 102, 102, 102, 102, 102, 102, 102, 102,
  104, 104, 5241, 5241, 104, 104, 5241, 4073, 99, 100, 99, 100, 99, 100, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100,
  105, 105, 105, 105, 153, 154, 153, 154, 106, 106, 106, 106, 153, 154, 153, 154, 99, 100, 99, 100, 99, 100, 99, 100,
  100, 100, 100, 100, 100, 100, 100, 100, 105, 105, 105, 105, 5243, 5243, 5243, 5243, 106, 106, 106, 106, 5243, 5243, 5243, 4073,
  99, 101, 99, 105, 99, 101, 99, 5097, 101, 101, 153, 159, 101, 101, 153, 5097, 105, 105, 105, 105, 153, 155, 153, 5097,
  107, 5225, 153, 5225, 153, 5225, 153, 5097, 99, 101, 99, 105, 99, 101, 99, 5097, 101, 101, 5241, 5241, 101, 101, 5241, 5097,
  105, 105, 105, 105, 5243, 5243, 5243, 5097, 107, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_20 : chkL 6 20480 L6_20 = true := by decide +kernel

theorem A6_20 : AllOK 6 0 21504 :=
  allOK_join 6 0 20480 21504 A6_19 (allOK_of 6 20480 21504 L6_20 (by decide +kernel) C6_20)

def L6_21 : List Nat := [
  91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92, 94, 95, 95, 95, 97, 97, 98, 119,
  94, 95, 95, 95, 97, 97, 98, 119, 91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92,
  94, 95, 95, 95, 97, 97, 98, 127, 94, 95, 95, 95, 97, 97, 98, 4073, 92, 92, 92, 92, 92, 92, 92, 92,
  92, 92, 92, 92, 92, 92, 92, 92, 95, 95, 95, 95, 98, 104, 98, 119, 95, 95, 95, 95, 98, 104, 98, 119,
  92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 95, 95, 95, 95, 98, 104, 98, 146,
  95, 95, 95, 95, 98, 104, 98, 4073, 91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92,
  97, 97, 98, 106, 97, 97, 98, 119, 97, 97, 98, 106, 97, 97, 98, 119, 91, 91, 92, 92, 91, 91, 92, 92,
  91, 91, 92, 92, 91, 91, 92, 92, 97, 97, 98, 106, 97, 97, 98, 127, 97, 97, 98, 106, 97, 97, 98, 4073,
  92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 98, 119, 98, 119, 98, 119, 98, 119,
  98, 119, 98, 119, 98, 119, 98, 119, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92,
  98, 128, 98, 146, 98, 128, 98, 146, 98, 128, 98, 306282, 98, 128, 98, 4073, 100, 100, 100, 100, 100, 100, 100, 100,
  100, 100, 100, 100, 100, 100, 100, 100, 103, 104, 103, 106, 103, 104, 103, 127, 103, 104, 103, 106, 103, 104, 103, 154,
  100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 103, 104, 103, 106, 103, 104, 103, 127,
  103, 104, 103, 106, 103, 104, 103, 4073, 101, 101, 6393, 6393, 101, 101, 6393, 6393, 101, 101, 6393, 6393, 101, 101, 6393, 6393,
  104, 104, 6393, 6393, 104, 104, 6393, 6393, 104, 104, 6393, 6393, 104, 104, 6393, 6393, 101, 101, 6393, 6393, 101, 101, 6393, 6393,
  101, 101, 6393, 6393, 101, 101, 6393, 6393, 104, 104, 6393, 6393, 104, 104, 6393, 6393, 104, 104, 6393, 6393, 104, 104, 6393, 4073,
  100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 106, 106, 106, 106, 127, 127, 127, 127,
  106, 106, 106, 106, 128, 128, 154, 154, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
  106, 106, 106, 106, 127, 127, 127, 127, 106, 106, 106, 106, 128, 128, 362590, 4073, 101, 101, 6393, 6393, 101, 101, 6393, 5097,
  101, 101, 6393, 6393, 101, 101, 6393, 5097, 107, 128, 6393, 6393, 128, 128, 6393, 5097, 107, 128, 6393, 6393, 128, 128, 6393, 5097,
  101, 101, 6393, 6393, 101, 101, 6393, 5097, 101, 101, 6393, 6393, 101, 101, 6393, 5097, 107, 128, 6393, 6393, 128, 128, 6393, 5097,
  107, 128, 6393, 6393, 128, 128, 6393, 4073, 91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92,
  94, 95, 95, 95, 97, 97, 98, 146, 94, 95, 95, 95, 97, 97, 98, 154, 91, 91, 92, 92, 91, 91, 92, 92,
  91, 91, 92, 92, 91, 91, 92, 92, 94, 95, 95, 95, 97, 97, 98, 146, 94, 95, 95, 95, 97, 97, 98, 4073,
  92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 95, 95, 95, 95, 98, 104, 98, 146,
  95, 95, 95, 95, 98, 104, 98, 235498, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92,
  95, 95, 95, 95, 98, 104, 98, 146, 95, 95, 95, 95, 98, 104, 98, 4073, 91, 91, 92, 92, 91, 91, 92, 92,
  91, 91, 92, 92, 91, 91, 92, 92, 97, 97, 98, 106, 97, 97, 98, 146, 97, 97, 98, 106, 97, 97, 98, 154,
  91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92, 91, 91, 92, 92, 97, 97, 98, 106, 97, 97, 98, 146,
  97, 97, 98, 106, 97, 97, 98, 4073, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92,
  98, 146, 98, 146, 98, 146, 98, 146, 98, 5225, 98, 5225, 98, 5225, 98, 5225, 92, 92, 92, 92, 92, 92, 92, 92,
  92, 92, 92, 92, 92, 92, 92, 92, 98, 146, 98, 146, 98, 146, 98, 146, 98, 5225, 98, 5225, 98, 5225, 98, 4073,
  100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 103, 104, 103, 106, 103, 104, 103, 154,
  103, 104, 103, 106, 103, 104, 103, 154, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
  103, 104, 103, 106, 103, 104, 103, 364382, 103, 104, 103, 106, 103, 104, 103, 4073, 101, 101, 6393, 6393, 101, 101, 6393, 6393,
  101, 101, 6393, 6393, 101, 101, 6393, 6393, 104, 104, 6393, 6393, 104, 104, 6393, 6393, 104, 104, 6393, 6393, 104, 104, 6393, 6393,
  101, 101, 6393, 6393, 101, 101, 6393, 6393, 101, 101, 5241, 5241, 101, 101, 5241, 5241, 104, 104, 6393, 6393, 104, 104, 6393, 6393,
  104, 104, 5241, 5241, 104, 104, 5241, 4073, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
  106, 106, 106, 106, 154, 154, 154, 154, 106, 106, 106, 106, 154, 154, 154, 154, 100, 100, 100, 100, 100, 100, 100, 100,
  100, 100, 100, 100, 100, 100, 100, 100, 106, 106, 106, 106, 5243, 5243, 5243, 5243, 106, 106, 106, 106, 5243, 5243, 5243, 4073,
  101, 101, 6393, 6393, 101, 101, 6393, 5097, 101, 101, 6393, 6393, 101, 101, 6393, 5097, 107, 155, 6393, 6393, 155, 155, 6393, 5097,
  107, 5225, 6393, 5225, 346210, 5225, 6393, 5097, 101, 101, 6393, 6393, 101, 101, 6393, 5097, 101, 101, 5241, 5241, 101, 101, 5241, 5097,
  107, 348002, 6393, 6393, 5243, 5243, 6393, 5097, 107, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_21 : chkL 6 21504 L6_21 = true := by decide +kernel

theorem A6_21 : AllOK 6 0 22528 :=
  allOK_join 6 0 21504 22528 A6_20 (allOK_of 6 21504 22528 L6_21 (by decide +kernel) C6_21)

def L6_22 : List Nat := [
  93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 123, 93, 93, 93, 93, 96, 96, 96, 96,
  94, 95, 95, 95, 97, 97, 98, 123, 93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 129,
  93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 4073, 93, 93, 93, 93, 96, 96, 96, 96,
  95, 95, 95, 95, 98, 104, 98, 123, 93, 93, 93, 93, 96, 96, 96, 96, 95, 95, 95, 95, 98, 104, 98, 123,
  93, 93, 93, 93, 96, 96, 96, 96, 95, 95, 95, 95, 98, 104, 98, 129, 93, 93, 93, 93, 96, 96, 96, 96,
  95, 95, 95, 95, 98, 104, 98, 4073, 96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 98, 106, 97, 97, 98, 123,
  96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 98, 106, 97, 97, 98, 123, 96, 96, 96, 96, 96, 96, 96, 96,
  97, 97, 98, 106, 97, 97, 98, 150, 96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 98, 106, 97, 97, 98, 4073,
  96, 96, 96, 96, 96, 96, 96, 96, 98, 123, 98, 123, 98, 123, 98, 123, 96, 96, 96, 96, 96, 96, 96, 96,
  98, 123, 98, 123, 98, 123, 98, 123, 96, 96, 96, 96, 96, 96, 96, 96, 98, 132, 98, 132, 98, 150, 98, 150,
  96, 96, 96, 96, 96, 96, 96, 96, 98, 132, 98, 132, 98, 306268, 98, 4073, 102, 102, 102, 102, 102, 102, 102, 102,
  103, 104, 103, 106, 103, 104, 103, 129, 102, 102, 102, 102, 102, 102, 102, 102, 103, 104, 103, 106, 103, 104, 103, 156,
  102, 102, 102, 102, 102, 102, 102, 102, 103, 104, 103, 106, 103, 104, 103, 129, 102, 102, 102, 102, 102, 102, 102, 102,
  103, 104, 103, 106, 103, 104, 103, 4073, 102, 102, 102, 102, 102, 102, 102, 102, 104, 104, 129, 129, 104, 104, 129, 129,
  102, 102, 102, 102, 102, 102, 102, 102, 104, 104, 132, 132, 104, 104, 156, 156, 102, 102, 102, 102, 102, 102, 102, 102,
  104, 104, 129, 129, 104, 104, 129, 129, 102, 102, 102, 102, 102, 102, 102, 102, 104, 104, 132, 132, 104, 104, 305246, 4073,
  105, 105, 105, 105, 6395, 6395, 6395, 6395, 106, 106, 106, 106, 6395, 6395, 6395, 6395, 105, 105, 105, 105, 6395, 6395, 6395, 6395,
  106, 106, 106, 106, 6395, 6395, 6395, 6395, 105, 105, 105, 105, 6395, 6395, 6395, 6395, 106, 106, 106, 106, 6395, 6395, 6395, 6395,
  105, 105, 105, 105, 6395, 6395, 6395, 6395, 106, 106, 106, 106, 6395, 6395, 6395, 4073, 105, 105, 105, 105, 6395, 6395, 6395, 5097,
  107, 132, 132, 132, 6395, 6395, 6395, 5097, 105, 105, 105, 105, 6395, 6395, 6395, 5097, 107, 132, 132, 132, 6395, 6395, 6395, 5097,
  105, 105, 105, 105, 6395, 6395, 6395, 5097, 107, 132, 132, 132, 6395, 6395, 6395, 5097, 105, 105, 105, 105, 6395, 6395, 6395, 5097,
  107, 132, 132, 132, 6395, 6395, 6395, 4073, 93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 150,
  93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 156, 93, 93, 93, 93, 96, 96, 96, 96,
  94, 95, 95, 95, 97, 97, 98, 150, 93, 93, 93, 93, 96, 96, 96, 96, 94, 95, 95, 95, 97, 97, 98, 4073,
  93, 93, 93, 93, 96, 96, 96, 96, 95, 95, 95, 95, 98, 104, 98, 150, 93, 93, 93, 93, 96, 96, 96, 96,
  95, 95, 95, 95, 98, 104, 98, 156, 93, 93, 93, 93, 96, 96, 96, 96, 95, 95, 95, 95, 98, 104, 98, 150,
  93, 93, 93, 93, 96, 96, 96, 96, 95, 95, 95, 95, 98, 104, 98, 4073, 96, 96, 96, 96, 96, 96, 96, 96,
  97, 97, 98, 106, 97, 97, 98, 150, 96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 98, 106, 97, 97, 98, 235484,
  96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 98, 106, 97, 97, 98, 150, 96, 96, 96, 96, 96, 96, 96, 96,
  97, 97, 98, 106, 97, 97, 98, 4073, 96, 96, 96, 96, 96, 96, 96, 96, 98, 150, 98, 150, 98, 150, 98, 150,
  96, 96, 96, 96, 96, 96, 96, 96, 98, 5225, 98, 5225, 98, 5225, 98, 5225, 96, 96, 96, 96, 96, 96, 96, 96,
  98, 150, 98, 150, 98, 150, 98, 150, 96, 96, 96, 96, 96, 96, 96, 96, 98, 5225, 98, 5225, 98, 5225, 98, 4073,
  102, 102, 102, 102, 102, 102, 102, 102, 103, 104, 103, 106, 103, 104, 103, 156, 102, 102, 102, 102, 102, 102, 102, 102,
  103, 104, 103, 106, 103, 104, 103, 156, 102, 102, 102, 102, 102, 102, 102, 102, 103, 104, 103, 106, 103, 104, 103, 235358,
  102, 102, 102, 102, 102, 102, 102, 102, 103, 104, 103, 106, 103, 104, 103, 4073, 102, 102, 102, 102, 102, 102, 102, 102,
  104, 104, 156, 156, 104, 104, 156, 156, 102, 102, 102, 102, 102, 102, 102, 102, 104, 104, 156, 156, 104, 104, 156, 156,
  102, 102, 102, 102, 102, 102, 102, 102, 104, 104, 5241, 5241, 104, 104, 5241, 5241, 102, 102, 102, 102, 102, 102, 102, 102,
  104, 104, 5241, 5241, 104, 104, 5241, 4073, 105, 105, 105, 105, 6395, 6395, 6395, 6395, 106, 106, 106, 106, 6395, 6395, 6395, 6395,
  105, 105, 105, 105, 6395, 6395, 6395, 6395, 106, 106, 106, 106, 6395, 6395, 6395, 6395, 105, 105, 105, 105, 6395, 6395, 6395, 6395,
  106, 106, 106, 106, 6395, 6395, 6395, 6395, 105, 105, 105, 105, 5243, 5243, 5243, 5243, 106, 106, 106, 106, 5243, 5243, 5243, 4073,
  105, 105, 105, 105, 6395, 6395, 6395, 5097, 107, 159, 159, 159, 6395, 6395, 6395, 5097, 105, 105, 105, 105, 6395, 6395, 6395, 5097,
  107, 5225, 210914, 5225, 6395, 5225, 6395, 5097, 105, 105, 105, 105, 6395, 6395, 6395, 5097, 107, 218978, 5241, 5241, 6395, 6395, 5241, 5097,
  105, 105, 105, 105, 5243, 5243, 5243, 5097, 107, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_22 : chkL 6 22528 L6_22 = true := by decide +kernel

theorem A6_22 : AllOK 6 0 23552 :=
  allOK_join 6 0 22528 23552 A6_21 (allOK_of 6 22528 23552 L6_22 (by decide +kernel) C6_22)

def L6_23 : List Nat := [
  94, 95, 95, 95, 97, 97, 98, 6121, 94, 95, 95, 95, 97, 97, 98, 6121, 94, 95, 95, 95, 97, 97, 98, 6121,
  94, 95, 95, 95, 97, 97, 98, 6121, 94, 95, 95, 95, 97, 97, 98, 6121, 94, 95, 95, 95, 97, 97, 98, 6121,
  94, 95, 95, 95, 97, 97, 98, 6121, 94, 95, 95, 95, 97, 97, 98, 4073, 95, 95, 95, 95, 98, 104, 98, 6121,
  95, 95, 95, 95, 98, 104, 98, 6121, 95, 95, 95, 95, 98, 104, 98, 6121, 95, 95, 95, 95, 98, 104, 98, 6121,
  95, 95, 95, 95, 98, 104, 98, 6121, 95, 95, 95, 95, 98, 104, 98, 6121, 95, 95, 95, 95, 98, 104, 98, 6121,
  95, 95, 95, 95, 98, 104, 98, 4073, 97, 97, 98, 106, 97, 97, 98, 6121, 97, 97, 98, 106, 97, 97, 98, 6121,
  97, 97, 98, 106, 97, 97, 98, 6121, 97, 97, 98, 106, 97, 97, 98, 6121, 97, 97, 98, 106, 97, 97, 98, 6121,
  97, 97, 98, 106, 97, 97, 98, 6121, 97, 97, 98, 106, 97, 97, 98, 6121, 97, 97, 98, 106, 97, 97, 98, 4073,
  98, 6377, 98, 6377, 98, 6377, 98, 6121, 98, 6377, 98, 6377, 98, 6377, 98, 6121, 98, 6377, 98, 6377, 98, 6377, 98, 6121,
  98, 6377, 98, 6377, 98, 6377, 98, 6121, 98, 6377, 98, 6377, 98, 6377, 98, 6121, 98, 6377, 98, 6377, 98, 6377, 98, 6121,
  98, 6377, 98, 6377, 98, 6377, 98, 6121, 98, 6377, 98, 6377, 98, 6377, 98, 4073, 103, 104, 103, 106, 103, 104, 103, 6121,
  103, 104, 103, 106, 103, 104, 103, 6121, 103, 104, 103, 106, 103, 104, 103, 6121, 103, 104, 103, 106, 103, 104, 103, 6121,
  103, 104, 103, 106, 103, 104, 103, 6121, 103, 104, 103, 106, 103, 104, 103, 6121, 103, 104, 103, 106, 103, 104, 103, 6121,
  103, 104, 103, 106, 103, 104, 103, 4073, 104, 104, 6393, 6393, 104, 104, 6393, 6121, 104, 104, 6393, 6393, 104, 104, 6393, 6121,
  104, 104, 6393, 6393, 104, 104, 6393, 6121, 104, 104, 6393, 6393, 104, 104, 6393, 6121, 104, 104, 6393, 6393, 104, 104, 6393, 6121,
  104, 104, 6393, 6393, 104, 104, 6393, 6121, 104, 104, 6393, 6393, 104, 104, 6393, 6121, 104, 104, 6393, 6393, 104, 104, 6393, 4073,
  106, 106, 106, 106, 6395, 6395, 6395, 6121, 106, 106, 106, 106, 6395, 6395, 6395, 6121, 106, 106, 106, 106, 6395, 6395, 6395, 6121,
  106, 106, 106, 106, 6395, 6395, 6395, 6121, 106, 106, 106, 106, 6395, 6395, 6395, 6121, 106, 106, 106, 106, 6395, 6395, 6395, 6121,
  106, 106, 106, 106, 6395, 6395, 6395, 6121, 106, 106, 106, 106, 6395, 6395, 6395, 4073, 107, 6377, 6393, 6377, 6395, 6377, 6393, 5097,
  107, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 107, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 107, 6377, 6393, 6377, 6395, 6377, 6393, 5097,
  107, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 107, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 107, 6377, 6393, 6377, 6395, 6377, 6393, 5097,
  107, 6377, 6393, 6377, 6395, 6377, 6393, 4073, 94, 95, 95, 95, 97, 97, 98, 6121, 94, 95, 95, 95, 97, 97, 98, 6121,
  94, 95, 95, 95, 97, 97, 98, 6121, 94, 95, 95, 95, 97, 97, 98, 6121, 94, 95, 95, 95, 97, 97, 98, 6121,
  94, 95, 95, 95, 97, 97, 98, 6121, 94, 95, 95, 95, 97, 97, 98, 6121, 94, 95, 95, 95, 97, 97, 98, 4073,
  95, 95, 95, 95, 98, 104, 98, 6121, 95, 95, 95, 95, 98, 104, 98, 6121, 95, 95, 95, 95, 98, 104, 98, 6121,
  95, 95, 95, 95, 98, 104, 98, 6121, 95, 95, 95, 95, 98, 104, 98, 6121, 95, 95, 95, 95, 98, 104, 98, 6121,
  95, 95, 95, 95, 98, 104, 98, 6121, 95, 95, 95, 95, 98, 104, 98, 4073, 97, 97, 98, 106, 97, 97, 98, 6121,
  97, 97, 98, 106, 97, 97, 98, 6121, 97, 97, 98, 106, 97, 97, 98, 6121, 97, 97, 98, 106, 97, 97, 98, 6121,
  97, 97, 98, 106, 97, 97, 98, 6121, 97, 97, 98, 106, 97, 97, 98, 6121, 97, 97, 98, 106, 97, 97, 98, 6121,
  97, 97, 98, 106, 97, 97, 98, 4073, 98, 6377, 98, 6377, 98, 6377, 98, 6121, 98, 6377, 98, 6377, 98, 6377, 98, 6121,
  98, 6377, 98, 6377, 98, 6377, 98, 6121, 98, 5225, 98, 5225, 98, 5225, 98, 6121, 98, 6377, 98, 6377, 98, 6377, 98, 6121,
  98, 6377, 98, 6377, 98, 6377, 98, 6121, 98, 6377, 98, 6377, 98, 6377, 98, 6121, 98, 5225, 98, 5225, 98, 5225, 98, 4073,
  103, 104, 103, 106, 103, 104, 103, 6121, 103, 104, 103, 106, 103, 104, 103, 6121, 103, 104, 103, 106, 103, 104, 103, 6121,
  103, 104, 103, 106, 103, 104, 103, 6121, 103, 104, 103, 106, 103, 104, 103, 6121, 103, 104, 103, 106, 103, 104, 103, 6121,
  103, 104, 103, 106, 103, 104, 103, 6121, 103, 104, 103, 106, 103, 104, 103, 4073, 104, 104, 6393, 6393, 104, 104, 6393, 6121,
  104, 104, 6393, 6393, 104, 104, 6393, 6121, 104, 104, 6393, 6393, 104, 104, 6393, 6121, 104, 104, 6393, 6393, 104, 104, 6393, 6121,
  104, 104, 6393, 6393, 104, 104, 6393, 6121, 104, 104, 5241, 5241, 104, 104, 5241, 6121, 104, 104, 6393, 6393, 104, 104, 6393, 6121,
  104, 104, 5241, 5241, 104, 104, 5241, 4073, 106, 106, 106, 106, 6395, 6395, 6395, 6121, 106, 106, 106, 106, 6395, 6395, 6395, 6121,
  106, 106, 106, 106, 6395, 6395, 6395, 6121, 106, 106, 106, 106, 6395, 6395, 6395, 6121, 106, 106, 106, 106, 6395, 6395, 6395, 6121,
  106, 106, 106, 106, 6395, 6395, 6395, 6121, 106, 106, 106, 106, 5243, 5243, 5243, 6121, 106, 106, 106, 106, 5243, 5243, 5243, 4073,
  107, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 107, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 107, 6377, 6393, 6377, 6395, 6377, 6393, 5097,
  107, 5225, 6393, 5225, 6395, 5225, 6393, 5097, 107, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 107, 6377, 5241, 6377, 6395, 6377, 5241, 5097,
  107, 6377, 6393, 6377, 5243, 6377, 6393, 5097, 107, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_23 : chkL 6 23552 L6_23 = true := by decide +kernel

theorem A6_23 : AllOK 6 0 24576 :=
  allOK_join 6 0 23552 24576 A6_22 (allOK_of 6 23552 24576 L6_23 (by decide +kernel) C6_23)

def L6_24 : List Nat := [
  108, 109, 109, 109, 111, 111, 112, 113, 108, 110, 110, 110, 111, 111, 113, 113, 108, 109, 109, 109, 114, 114, 115, 115,
  108, 110, 110, 110, 114, 114, 116, 119, 108, 109, 109, 109, 111, 111, 112, 113, 108, 110, 110, 110, 111, 111, 113, 113,
  108, 109, 109, 109, 114, 114, 115, 115, 108, 110, 110, 110, 114, 114, 116, 4073, 108, 110, 110, 110, 111, 111, 113, 113,
  108, 110, 110, 110, 111, 111, 113, 113, 108, 110, 110, 110, 114, 114, 116, 119, 108, 110, 110, 110, 114, 114, 116, 119,
  108, 110, 110, 110, 111, 111, 113, 113, 108, 110, 110, 110, 111, 111, 113, 113, 108, 110, 110, 110, 114, 114, 116, 140,
  108, 110, 110, 110, 114, 114, 116, 4073, 108, 109, 109, 109, 114, 114, 115, 115, 108, 110, 110, 110, 114, 114, 116, 119,
  108, 109, 109, 109, 114, 114, 115, 115, 108, 110, 110, 110, 114, 114, 116, 119, 108, 109, 109, 109, 114, 114, 115, 115,
  108, 110, 110, 110, 114, 114, 116, 142, 108, 109, 109, 109, 114, 114, 115, 115, 108, 110, 110, 110, 114, 114, 116, 4073,
  108, 110, 110, 110, 114, 114, 116, 119, 108, 110, 110, 110, 114, 114, 116, 119, 108, 110, 110, 110, 114, 114, 116, 119,
  108, 110, 110, 110, 114, 114, 116, 119, 108, 110, 110, 110, 114, 114, 116, 146, 108, 110, 110, 110, 114, 114, 116, 150,
  108, 110, 110, 110, 114, 114, 116, 146, 108, 110, 110, 110, 114, 114, 116, 4073, 108, 109, 109, 109, 111, 111, 112, 113,
  108, 110, 110, 110, 111, 111, 113, 113, 108, 109, 109, 109, 114, 114, 115, 115, 108, 110, 110, 110, 114, 114, 116, 154,
  108, 109, 109, 109, 111, 111, 112, 113, 108, 110, 110, 110, 111, 111, 113, 113, 108, 109, 109, 109, 114, 114, 115, 115,
  108, 110, 110, 110, 114, 114, 116, 4073, 108, 110, 110, 110, 111, 111, 113, 113, 108, 110, 110, 110, 111, 111, 113, 113,
  108, 110, 110, 110, 114, 114, 116, 140, 108, 110, 110, 110, 114, 114, 116, 156, 108, 110, 110, 110, 111, 111, 113, 113,
  108, 110, 110, 110, 111, 111, 113, 113, 108, 110, 110, 110, 114, 114, 116, 140, 108, 110, 110, 110, 114, 114, 116, 4073,
  108, 109, 109, 109, 114, 114, 115, 115, 108, 110, 110, 110, 114, 114, 116, 142, 108, 109, 109, 109, 114, 114, 115, 115,
  108, 110, 110, 110, 114, 114, 116, 154, 108, 109, 109, 109, 114, 114, 115, 115, 108, 110, 110, 110, 114, 114, 116, 142,
  108, 109, 109, 109, 114, 114, 115, 115, 108, 110, 110, 110, 114, 114, 116, 4073, 108, 110, 110, 110, 114, 114, 116, 5097,
  108, 110, 110, 110, 114, 114, 116, 5097, 108, 110, 110, 110, 114, 114, 116, 5097, 108, 110, 110, 110, 114, 114, 116, 5097,
  108, 110, 110, 110, 114, 114, 116, 5097, 108, 110, 110, 110, 114, 114, 116, 5097, 108, 110, 110, 110, 114, 114, 116, 5097,
  108, 110, 110, 110, 114, 114, 116, 4073, 135, 136, 136, 136, 138, 138, 139, 140, 135, 136, 136, 136, 138, 138, 139, 142,
  135, 136, 136, 136, 138, 138, 139, 140, 135, 136, 136, 136, 138, 138, 139, 154, 135, 136, 136, 136, 138, 138, 139, 140,
  135, 136, 136, 136, 138, 138, 139, 142, 135, 136, 136, 136, 138, 138, 139, 140, 135, 136, 136, 136, 138, 138, 139, 4073,
  135, 137, 137, 137, 138, 138, 140, 140, 135, 138, 144, 147, 138, 138, 144, 150, 135, 137, 137, 137, 138, 138, 140, 140,
  135, 138, 144, 147, 138, 138, 144, 156, 135, 137, 137, 137, 138, 138, 140, 140, 135, 138, 144, 147, 138, 138, 144, 150,
  135, 137, 137, 137, 138, 138, 140, 140, 135, 138, 144, 147, 138, 138, 144, 4073, 135, 136, 136, 136, 141, 141, 142, 142,
  135, 136, 136, 136, 141, 141, 142, 142, 135, 136, 136, 136, 144, 145, 144, 146, 135, 136, 136, 136, 144, 145, 144, 154,
  135, 136, 136, 136, 141, 141, 142, 142, 135, 136, 136, 136, 141, 141, 142, 142, 135, 136, 136, 136, 144, 145, 144, 146,
  135, 136, 136, 136, 144, 145, 144, 4073, 135, 137, 137, 137, 141, 141, 143, 146, 135, 141, 144, 150, 141, 141, 144, 150,
  135, 137, 137, 137, 144, 146, 144, 146, 135, 5225, 144, 5225, 144, 5225, 144, 5225, 135, 137, 137, 137, 141, 141, 143, 146,
  135, 141, 144, 150, 141, 141, 144, 150, 135, 137, 137, 137, 144, 146, 144, 146, 135, 5225, 144, 5225, 144, 5225, 144, 4073,
  135, 136, 136, 136, 138, 138, 139, 140, 135, 136, 136, 136, 138, 138, 139, 142, 135, 136, 136, 136, 138, 138, 139, 140,
  135, 136, 136, 136, 138, 138, 139, 154, 135, 136, 136, 136, 138, 138, 139, 140, 135, 136, 136, 136, 138, 138, 139, 142,
  135, 136, 136, 136, 138, 138, 139, 140, 135, 136, 136, 136, 138, 138, 139, 4073, 135, 137, 137, 137, 138, 138, 140, 140,
  135, 138, 153, 156, 138, 138, 153, 156, 135, 137, 137, 137, 138, 138, 140, 140, 135, 138, 153, 156, 138, 138, 153, 156,
  135, 137, 137, 137, 138, 138, 140, 140, 135, 138, 5241, 5241, 138, 138, 5241, 5241, 135, 137, 137, 137, 138, 138, 140, 140,
  135, 138, 5241, 5241, 138, 138, 5241, 4073, 135, 136, 136, 136, 141, 141, 142, 142, 135, 136, 136, 136, 141, 141, 142, 142,
  135, 136, 136, 136, 153, 154, 153, 154, 135, 136, 136, 136, 153, 154, 153, 154, 135, 136, 136, 136, 141, 141, 142, 142,
  135, 136, 136, 136, 141, 141, 142, 142, 135, 136, 136, 136, 5243, 5243, 5243, 5243, 135, 136, 136, 136, 5243, 5243, 5243, 4073,
  135, 137, 137, 137, 141, 141, 143, 5097, 135, 141, 153, 159, 141, 141, 153, 5097, 135, 137, 137, 137, 153, 155, 153, 5097,
  135, 5225, 153, 5225, 153, 5225, 153, 5097, 135, 137, 137, 137, 141, 141, 143, 5097, 135, 141, 5241, 5241, 141, 141, 5241, 5097,
  135, 137, 137, 137, 5243, 5243, 5243, 5097, 135, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_24 : chkL 6 24576 L6_24 = true := by decide +kernel

theorem A6_24 : AllOK 6 0 25600 :=
  allOK_join 6 0 24576 25600 A6_23 (allOK_of 6 24576 25600 L6_24 (by decide +kernel) C6_24)

def L6_25 : List Nat := [
  109, 109, 109, 109, 112, 113, 112, 113, 110, 110, 110, 110, 113, 113, 113, 113, 109, 109, 109, 109, 115, 115, 115, 115,
  110, 110, 110, 110, 116, 119, 116, 119, 109, 109, 109, 109, 112, 113, 112, 113, 110, 110, 110, 110, 113, 113, 113, 113,
  109, 109, 109, 109, 115, 115, 115, 115, 110, 110, 110, 110, 116, 128, 116, 4073, 110, 110, 110, 110, 113, 113, 113, 113,
  110, 110, 110, 110, 113, 113, 113, 113, 110, 110, 110, 110, 116, 119, 116, 119, 110, 110, 110, 110, 116, 119, 116, 119,
  110, 110, 110, 110, 113, 113, 113, 113, 110, 110, 110, 110, 113, 113, 113, 113, 110, 110, 110, 110, 116, 128, 116, 140,
  110, 110, 110, 110, 116, 128, 116, 4073, 109, 109, 109, 109, 115, 115, 115, 115, 110, 110, 110, 110, 116, 119, 116, 119,
  109, 109, 109, 109, 115, 115, 115, 115, 110, 110, 110, 110, 116, 119, 116, 119, 109, 109, 109, 109, 115, 115, 115, 115,
  110, 110, 110, 110, 116, 128, 116, 142, 109, 109, 109, 109, 115, 115, 115, 115, 110, 110, 110, 110, 116, 128, 116, 4073,
  110, 110, 110, 110, 116, 119, 116, 119, 110, 110, 110, 110, 116, 119, 116, 119, 110, 110, 110, 110, 116, 119, 116, 119,
  110, 110, 110, 110, 116, 119, 116, 119, 110, 110, 110, 110, 116, 128, 116, 146, 110, 110, 110, 110, 116, 128, 116, 307178,
  110, 110, 110, 110, 116, 128, 116, 146, 110, 110, 110, 110, 116, 128, 116, 4073, 109, 109, 109, 109, 112, 113, 112, 113,
  110, 110, 110, 110, 113, 113, 113, 113, 109, 109, 109, 109, 115, 115, 115, 115, 110, 110, 110, 110, 116, 128, 116, 154,
  109, 109, 109, 109, 112, 113, 112, 113, 110, 110, 110, 110, 113, 113, 113, 113, 109, 109, 109, 109, 115, 115, 115, 115,
  110, 110, 110, 110, 116, 128, 116, 4073, 110, 110, 110, 110, 113, 113, 113, 113, 110, 110, 110, 110, 113, 113, 113, 113,
  110, 110, 110, 110, 116, 128, 116, 140, 110, 110, 110, 110, 116, 128, 116, 242666, 110, 110, 110, 110, 113, 113, 113, 113,
  110, 110, 110, 110, 113, 113, 113, 113, 110, 110, 110, 110, 116, 128, 116, 140, 110, 110, 110, 110, 116, 128, 116, 4073,
  109, 109, 109, 109, 115, 115, 115, 115, 110, 110, 110, 110, 116, 128, 116, 142, 109, 109, 109, 109, 115, 115, 115, 115,
  110, 110, 110, 110, 116, 128, 116, 154, 109, 109, 109, 109, 115, 115, 115, 115, 110, 110, 110, 110, 116, 128, 116, 142,
  109, 109, 109, 109, 115, 115, 115, 115, 110, 110, 110, 110, 116, 128, 116, 4073, 110, 110, 110, 110, 116, 128, 116, 5097,
  110, 110, 110, 110, 116, 128, 116, 5097, 110, 110, 110, 110, 116, 128, 116, 5097, 110, 110, 110, 110, 116, 128, 116, 5097,
  110, 110, 110, 110, 116, 128, 116, 5097, 110, 110, 110, 110, 116, 128, 116, 5097, 110, 110, 110, 110, 116, 128, 116, 5097,
  110, 110, 110, 110, 116, 128, 116, 4073, 136, 136, 136, 136, 139, 140, 139, 140, 136, 136, 136, 136, 139, 142, 139, 142,
  136, 136, 136, 136, 139, 140, 139, 140, 136, 136, 136, 136, 139, 145, 139, 154, 136, 136, 136, 136, 139, 140, 139, 140,
  136, 136, 136, 136, 139, 142, 139, 142, 136, 136, 136, 136, 139, 140, 139, 140, 136, 136, 136, 136, 139, 145, 139, 4073,
  137, 137, 137, 137, 140, 140, 140, 140, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 137, 137, 137, 137, 140, 140, 140, 140,
  6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 137, 137, 137, 137, 140, 140, 140, 140, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409,
  137, 137, 137, 137, 140, 140, 140, 140, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 4073, 136, 136, 136, 136, 142, 142, 142, 142,
  136, 136, 136, 136, 142, 142, 142, 142, 136, 136, 136, 136, 145, 145, 146, 146, 136, 136, 136, 136, 145, 145, 154, 154,
  136, 136, 136, 136, 142, 142, 142, 142, 136, 136, 136, 136, 142, 142, 142, 142, 136, 136, 136, 136, 145, 145, 146, 146,
  136, 136, 136, 136, 145, 145, 362464, 4073, 137, 137, 137, 137, 143, 146, 143, 146, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409,
  137, 137, 137, 137, 146, 146, 146, 146, 6409, 5225, 6409, 5225, 6409, 5225, 6409, 5225, 137, 137, 137, 137, 143, 146, 143, 146,
  6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 137, 137, 137, 137, 146, 146, 146, 146, 6409, 5225, 6409, 5225, 6409, 5225, 6409, 4073,
  136, 136, 136, 136, 139, 140, 139, 140, 136, 136, 136, 136, 139, 142, 139, 142, 136, 136, 136, 136, 139, 140, 139, 140,
  136, 136, 136, 136, 139, 154, 139, 154, 136, 136, 136, 136, 139, 140, 139, 140, 136, 136, 136, 136, 139, 142, 139, 142,
  136, 136, 136, 136, 139, 140, 139, 140, 136, 136, 136, 136, 139, 363360, 139, 4073, 137, 137, 137, 137, 140, 140, 140, 140,
  6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 137, 137, 137, 137, 140, 140, 140, 140, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409,
  137, 137, 137, 137, 140, 140, 140, 140, 6409, 6409, 5241, 5241, 6409, 6409, 5241, 5241, 137, 137, 137, 137, 140, 140, 140, 140,
  6409, 6409, 5241, 5241, 6409, 6409, 5241, 4073, 136, 136, 136, 136, 142, 142, 142, 142, 136, 136, 136, 136, 142, 142, 142, 142,
  136, 136, 136, 136, 154, 154, 154, 154, 136, 136, 136, 136, 154, 154, 154, 154, 136, 136, 136, 136, 142, 142, 142, 142,
  136, 136, 136, 136, 142, 142, 142, 142, 136, 136, 136, 136, 5243, 5243, 5243, 5243, 136, 136, 136, 136, 5243, 5243, 5243, 4073,
  137, 137, 137, 137, 143, 155, 143, 5097, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 5097, 137, 137, 137, 137, 155, 155, 354274, 5097,
  6409, 5225, 6409, 5225, 6409, 5225, 6409, 5097, 137, 137, 137, 137, 143, 355170, 143, 5097, 6409, 6409, 5241, 5241, 6409, 6409, 5241, 5097,
  137, 137, 137, 137, 5243, 5243, 5243, 5097, 6409, 5225, 5241, 5225, 6409, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_25 : chkL 6 25600 L6_25 = true := by decide +kernel

theorem A6_25 : AllOK 6 0 26624 :=
  allOK_join 6 0 25600 26624 A6_24 (allOK_of 6 25600 26624 L6_25 (by decide +kernel) C6_25)

def L6_26 : List Nat := [
  111, 111, 112, 113, 111, 111, 112, 113, 111, 111, 113, 113, 111, 111, 113, 113, 114, 114, 115, 115, 114, 114, 115, 115,
  114, 114, 116, 123, 114, 114, 116, 123, 111, 111, 112, 113, 111, 111, 112, 113, 111, 111, 113, 113, 111, 111, 113, 113,
  114, 114, 115, 115, 114, 114, 115, 115, 114, 114, 116, 132, 114, 114, 116, 4073, 111, 111, 113, 113, 111, 111, 113, 113,
  111, 111, 113, 113, 111, 111, 113, 113, 114, 114, 116, 123, 114, 114, 116, 123, 114, 114, 116, 123, 114, 114, 116, 123,
  111, 111, 113, 113, 111, 111, 113, 113, 111, 111, 113, 113, 111, 111, 113, 113, 114, 114, 116, 132, 114, 114, 116, 140,
  114, 114, 116, 132, 114, 114, 116, 4073, 114, 114, 115, 115, 114, 114, 115, 115, 114, 114, 116, 123, 114, 114, 116, 123,
  114, 114, 115, 115, 114, 114, 115, 115, 114, 114, 116, 123, 114, 114, 116, 123, 114, 114, 115, 115, 114, 114, 115, 115,
  114, 114, 116, 132, 114, 114, 116, 142, 114, 114, 115, 115, 114, 114, 115, 115, 114, 114, 116, 132, 114, 114, 116, 4073,
  114, 114, 116, 123, 114, 114, 116, 123, 114, 114, 116, 123, 114, 114, 116, 123, 114, 114, 116, 123, 114, 114, 116, 123,
  114, 114, 116, 123, 114, 114, 116, 123, 114, 114, 116, 132, 114, 114, 116, 150, 114, 114, 116, 132, 114, 114, 116, 150,
  114, 114, 116, 132, 114, 114, 116, 307164, 114, 114, 116, 132, 114, 114, 116, 4073, 111, 111, 112, 113, 111, 111, 112, 113,
  111, 111, 113, 113, 111, 111, 113, 113, 114, 114, 115, 115, 114, 114, 115, 115, 114, 114, 116, 132, 114, 114, 116, 156,
  111, 111, 112, 113, 111, 111, 112, 113, 111, 111, 113, 113, 111, 111, 113, 113, 114, 114, 115, 115, 114, 114, 115, 115,
  114, 114, 116, 132, 114, 114, 116, 4073, 111, 111, 113, 113, 111, 111, 113, 113, 111, 111, 113, 113, 111, 111, 113, 113,
  114, 114, 116, 132, 114, 114, 116, 140, 114, 114, 116, 132, 114, 114, 116, 156, 111, 111, 113, 113, 111, 111, 113, 113,
  111, 111, 113, 113, 111, 111, 113, 113, 114, 114, 116, 132, 114, 114, 116, 140, 114, 114, 116, 132, 114, 114, 116, 4073,
  114, 114, 115, 115, 114, 114, 115, 115, 114, 114, 116, 132, 114, 114, 116, 142, 114, 114, 115, 115, 114, 114, 115, 115,
  114, 114, 116, 132, 114, 114, 116, 242652, 114, 114, 115, 115, 114, 114, 115, 115, 114, 114, 116, 132, 114, 114, 116, 142,
  114, 114, 115, 115, 114, 114, 115, 115, 114, 114, 116, 132, 114, 114, 116, 4073, 114, 114, 116, 132, 114, 114, 116, 5097,
  114, 114, 116, 132, 114, 114, 116, 5097, 114, 114, 116, 132, 114, 114, 116, 5097, 114, 114, 116, 132, 114, 114, 116, 5097,
  114, 114, 116, 132, 114, 114, 116, 5097, 114, 114, 116, 132, 114, 114, 116, 5097, 114, 114, 116, 132, 114, 114, 116, 5097,
  114, 114, 116, 132, 114, 114, 116, 4073, 138, 138, 139, 140, 138, 138, 139, 140, 138, 138, 139, 142, 138, 138, 139, 142,
  138, 138, 139, 140, 138, 138, 139, 140, 138, 138, 139, 147, 138, 138, 139, 156, 138, 138, 139, 140, 138, 138, 139, 140,
  138, 138, 139, 142, 138, 138, 139, 142, 138, 138, 139, 140, 138, 138, 139, 140, 138, 138, 139, 147, 138, 138, 139, 4073,
  138, 138, 140, 140, 138, 138, 140, 140, 138, 138, 147, 147, 138, 138, 150, 150, 138, 138, 140, 140, 138, 138, 140, 140,
  138, 138, 147, 147, 138, 138, 156, 156, 138, 138, 140, 140, 138, 138, 140, 140, 138, 138, 147, 147, 138, 138, 150, 150,
  138, 138, 140, 140, 138, 138, 140, 140, 138, 138, 147, 147, 138, 138, 305120, 4073, 141, 141, 142, 142, 141, 141, 142, 142,
  141, 141, 142, 142, 141, 141, 142, 142, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411,
  141, 141, 142, 142, 141, 141, 142, 142, 141, 141, 142, 142, 141, 141, 142, 142, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411,
  6411, 6411, 6411, 6411, 6411, 6411, 6411, 4073, 141, 141, 143, 150, 141, 141, 143, 150, 141, 141, 150, 150, 141, 141, 150, 150,
  6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 5225, 6411, 5225, 6411, 5225, 6411, 5225, 141, 141, 143, 150, 141, 141, 143, 150,
  141, 141, 150, 150, 141, 141, 150, 150, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 5225, 6411, 5225, 6411, 5225, 6411, 4073,
  138, 138, 139, 140, 138, 138, 139, 140, 138, 138, 139, 142, 138, 138, 139, 142, 138, 138, 139, 140, 138, 138, 139, 140,
  138, 138, 139, 156, 138, 138, 139, 156, 138, 138, 139, 140, 138, 138, 139, 140, 138, 138, 139, 142, 138, 138, 139, 142,
  138, 138, 139, 140, 138, 138, 139, 140, 138, 138, 139, 169824, 138, 138, 139, 4073, 138, 138, 140, 140, 138, 138, 140, 140,
  138, 138, 156, 156, 138, 138, 156, 156, 138, 138, 140, 140, 138, 138, 140, 140, 138, 138, 156, 156, 138, 138, 156, 156,
  138, 138, 140, 140, 138, 138, 140, 140, 138, 138, 5241, 5241, 138, 138, 5241, 5241, 138, 138, 140, 140, 138, 138, 140, 140,
  138, 138, 5241, 5241, 138, 138, 5241, 4073, 141, 141, 142, 142, 141, 141, 142, 142, 141, 141, 142, 142, 141, 141, 142, 142,
  6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 141, 141, 142, 142, 141, 141, 142, 142,
  141, 141, 142, 142, 141, 141, 142, 142, 6411, 6411, 6411, 6411, 5243, 5243, 5243, 5243, 6411, 6411, 6411, 6411, 5243, 5243, 5243, 4073,
  141, 141, 143, 159, 141, 141, 143, 5097, 141, 141, 159, 159, 141, 141, 239586, 5097, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 5097,
  6411, 5225, 6411, 5225, 6411, 5225, 6411, 5097, 141, 141, 143, 161634, 141, 141, 143, 5097, 141, 141, 5241, 5241, 141, 141, 5241, 5097,
  6411, 6411, 6411, 6411, 5243, 5243, 5243, 5097, 6411, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_26 : chkL 6 26624 L6_26 = true := by decide +kernel

theorem A6_26 : AllOK 6 0 27648 :=
  allOK_join 6 0 26624 27648 A6_25 (allOK_of 6 26624 27648 L6_26 (by decide +kernel) C6_26)

def L6_27 : List Nat := [
  112, 113, 112, 113, 112, 113, 112, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115,
  116, 6249, 116, 6249, 116, 6249, 116, 6249, 112, 113, 112, 113, 112, 113, 112, 113, 113, 113, 113, 113, 113, 113, 113, 113,
  115, 115, 115, 115, 115, 115, 115, 115, 116, 6249, 116, 6249, 116, 6249, 116, 4073, 113, 113, 113, 113, 113, 113, 113, 113,
  113, 113, 113, 113, 113, 113, 113, 113, 116, 140, 116, 140, 116, 140, 116, 140, 116, 6249, 116, 6249, 116, 6249, 116, 6249,
  113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 116, 140, 116, 140, 116, 140, 116, 140,
  116, 6249, 116, 6249, 116, 6249, 116, 4073, 115, 115, 115, 115, 115, 115, 115, 115, 116, 142, 116, 142, 116, 142, 116, 142,
  115, 115, 115, 115, 115, 115, 115, 115, 116, 6249, 116, 6249, 116, 6249, 116, 6249, 115, 115, 115, 115, 115, 115, 115, 115,
  116, 142, 116, 142, 116, 142, 116, 142, 115, 115, 115, 115, 115, 115, 115, 115, 116, 6249, 116, 6249, 116, 6249, 116, 4073,
  116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377,
  116, 6249, 116, 6249, 116, 6249, 116, 6249, 116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6377,
  116, 6377, 116, 6377, 116, 6377, 116, 6377, 116, 6249, 116, 6249, 116, 6249, 116, 4073, 112, 113, 112, 113, 112, 113, 112, 113,
  113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 116, 6249, 116, 6249, 116, 6249, 116, 6249,
  112, 113, 112, 113, 112, 113, 112, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115,
  116, 6249, 116, 6249, 116, 6249, 116, 4073, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113,
  116, 140, 116, 140, 116, 140, 116, 140, 116, 6249, 116, 6249, 116, 6249, 116, 6249, 113, 113, 113, 113, 113, 113, 113, 113,
  113, 113, 113, 113, 113, 113, 113, 113, 116, 140, 116, 140, 116, 140, 116, 140, 116, 6249, 116, 6249, 116, 6249, 116, 4073,
  115, 115, 115, 115, 115, 115, 115, 115, 116, 142, 116, 142, 116, 142, 116, 142, 115, 115, 115, 115, 115, 115, 115, 115,
  116, 6249, 116, 6249, 116, 6249, 116, 6249, 115, 115, 115, 115, 115, 115, 115, 115, 116, 142, 116, 142, 116, 142, 116, 142,
  115, 115, 115, 115, 115, 115, 115, 115, 116, 6249, 116, 6249, 116, 6249, 116, 4073, 116, 6377, 116, 6377, 116, 6377, 116, 5097,
  116, 6377, 116, 6377, 116, 6377, 116, 5097, 116, 6377, 116, 6377, 116, 6377, 116, 5097, 116, 6249, 116, 6249, 116, 6249, 116, 5097,
  116, 6377, 116, 6377, 116, 6377, 116, 5097, 116, 6377, 116, 6377, 116, 6377, 116, 5097, 116, 6377, 116, 6377, 116, 6377, 116, 5097,
  116, 6249, 116, 6249, 116, 6249, 116, 4073, 139, 140, 139, 140, 139, 140, 139, 140, 139, 142, 139, 142, 139, 142, 139, 142,
  139, 140, 139, 140, 139, 140, 139, 140, 139, 6249, 139, 6249, 139, 6249, 139, 6249, 139, 140, 139, 140, 139, 140, 139, 140,
  139, 142, 139, 142, 139, 142, 139, 142, 139, 140, 139, 140, 139, 140, 139, 140, 139, 6249, 139, 6249, 139, 6249, 139, 4073,
  140, 140, 140, 140, 140, 140, 140, 140, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 140, 140, 140, 140, 140, 140, 140, 140,
  6409, 6249, 6409, 6249, 6409, 6249, 6409, 6249, 140, 140, 140, 140, 140, 140, 140, 140, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409,
  140, 140, 140, 140, 140, 140, 140, 140, 6409, 6249, 6409, 6249, 6409, 6249, 6409, 4073, 142, 142, 142, 142, 142, 142, 142, 142,
  142, 142, 142, 142, 142, 142, 142, 142, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6249, 6411, 6249, 6411, 6249, 6411, 6249,
  142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411,
  6411, 6249, 6411, 6249, 6411, 6249, 6411, 4073, 143, 6377, 143, 6377, 143, 6377, 143, 6377, 6409, 6377, 6409, 6377, 6409, 6377, 6409, 6377,
  6411, 6377, 6411, 6377, 6411, 6377, 6411, 6377, 6409, 5225, 6409, 5225, 6409, 5225, 6409, 5225, 143, 6377, 143, 6377, 143, 6377, 143, 6377,
  6409, 6377, 6409, 6377, 6409, 6377, 6409, 6377, 6411, 6377, 6411, 6377, 6411, 6377, 6411, 6377, 6409, 5225, 6409, 5225, 6409, 5225, 6409, 4073,
  139, 140, 139, 140, 139, 140, 139, 140, 139, 142, 139, 142, 139, 142, 139, 142, 139, 140, 139, 140, 139, 140, 139, 140,
  139, 6249, 139, 6249, 139, 6249, 139, 6249, 139, 140, 139, 140, 139, 140, 139, 140, 139, 142, 139, 142, 139, 142, 139, 142,
  139, 140, 139, 140, 139, 140, 139, 140, 139, 6249, 139, 6249, 139, 6249, 139, 4073, 140, 140, 140, 140, 140, 140, 140, 140,
  6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 140, 140, 140, 140, 140, 140, 140, 140, 6409, 6249, 6409, 6249, 6409, 6249, 6409, 6249,
  140, 140, 140, 140, 140, 140, 140, 140, 6409, 6409, 5241, 5241, 6409, 6409, 5241, 5241, 140, 140, 140, 140, 140, 140, 140, 140,
  6409, 6249, 5241, 6249, 6409, 6249, 5241, 4073, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142, 142,
  6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6249, 6411, 6249, 6411, 6249, 6411, 6249, 142, 142, 142, 142, 142, 142, 142, 142,
  142, 142, 142, 142, 142, 142, 142, 142, 6411, 6411, 6411, 6411, 5243, 5243, 5243, 5243, 6411, 6249, 6411, 6249, 5243, 6249, 5243, 4073,
  143, 6377, 143, 6377, 143, 6377, 143, 5097, 6409, 6377, 6409, 6377, 6409, 6377, 6409, 5097, 6411, 6377, 6411, 6377, 6411, 6377, 6411, 5097,
  6409, 5225, 6409, 5225, 6409, 5225, 6409, 5097, 143, 6377, 143, 6377, 143, 6377, 143, 5097, 6409, 6377, 5241, 6377, 6409, 6377, 5241, 5097,
  6411, 6377, 6411, 6377, 5243, 6377, 5243, 5097, 6409, 5225, 5241, 5225, 6409, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_27 : chkL 6 27648 L6_27 = true := by decide +kernel

theorem A6_27 : AllOK 6 0 28672 :=
  allOK_join 6 0 27648 28672 A6_26 (allOK_of 6 27648 28672 L6_27 (by decide +kernel) C6_27)

def L6_28 : List Nat := [
  117, 118, 117, 119, 117, 118, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 118, 117, 119, 117, 118, 117, 119,
  117, 119, 117, 119, 117, 119, 117, 119, 126, 127, 126, 127, 126, 127, 126, 127, 126, 128, 126, 129, 126, 128, 126, 129,
  126, 127, 126, 127, 126, 127, 126, 127, 126, 128, 126, 132, 126, 128, 126, 4073, 117, 119, 117, 119, 117, 119, 117, 119,
  117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119,
  126, 128, 126, 129, 126, 128, 126, 129, 126, 128, 126, 129, 126, 128, 126, 129, 126, 128, 126, 132, 126, 128, 126, 146,
  126, 128, 126, 132, 126, 128, 126, 4073, 117, 118, 117, 119, 117, 118, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119,
  117, 118, 117, 119, 117, 118, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 126, 127, 126, 127, 126, 127, 126, 127,
  126, 128, 126, 132, 126, 128, 126, 150, 126, 127, 126, 127, 126, 127, 126, 127, 126, 128, 126, 132, 126, 128, 126, 4073,
  117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119, 117, 119,
  117, 119, 117, 119, 117, 119, 117, 119, 126, 128, 126, 132, 126, 128, 126, 146, 126, 128, 126, 132, 126, 128, 126, 150,
  126, 128, 126, 132, 126, 128, 126, 146, 126, 128, 126, 132, 126, 128, 126, 4073, 126, 127, 126, 127, 126, 127, 126, 127,
  126, 128, 126, 129, 126, 128, 126, 129, 126, 127, 126, 127, 126, 127, 126, 127, 126, 128, 126, 132, 126, 128, 126, 154,
  126, 127, 126, 127, 126, 127, 126, 127, 126, 128, 126, 129, 126, 128, 126, 129, 126, 127, 126, 127, 126, 127, 126, 127,
  126, 128, 126, 132, 126, 128, 126, 4073, 126, 128, 126, 129, 126, 128, 126, 129, 126, 128, 126, 129, 126, 128, 126, 129,
  126, 128, 126, 132, 126, 128, 126, 156, 126, 128, 126, 132, 126, 128, 126, 156, 126, 128, 126, 129, 126, 128, 126, 129,
  126, 128, 126, 129, 126, 128, 126, 129, 126, 128, 126, 132, 126, 128, 126, 307038, 126, 128, 126, 132, 126, 128, 126, 4073,
  126, 127, 126, 127, 126, 127, 126, 127, 126, 128, 126, 132, 126, 128, 126, 154, 126, 127, 126, 127, 126, 127, 126, 127,
  126, 128, 126, 132, 126, 128, 126, 154, 126, 127, 126, 127, 126, 127, 126, 127, 126, 128, 126, 132, 126, 128, 126, 242526,
  126, 127, 126, 127, 126, 127, 126, 127, 126, 128, 126, 132, 126, 128, 126, 4073, 126, 128, 126, 132, 126, 128, 126, 5097,
  126, 128, 126, 132, 126, 128, 126, 5097, 126, 128, 126, 132, 126, 128, 126, 5097, 126, 128, 126, 132, 126, 128, 126, 5097,
  126, 128, 126, 132, 126, 128, 126, 5097, 126, 128, 126, 132, 126, 128, 126, 5097, 126, 128, 126, 132, 126, 128, 126, 5097,
  126, 128, 126, 132, 126, 128, 126, 4073, 144, 145, 144, 146, 144, 145, 144, 146, 144, 145, 144, 147, 144, 145, 144, 150,
  144, 145, 144, 146, 144, 145, 144, 146, 144, 145, 144, 147, 144, 145, 144, 154, 144, 145, 144, 146, 144, 145, 144, 146,
  144, 145, 144, 147, 144, 145, 144, 150, 144, 145, 144, 146, 144, 145, 144, 146, 144, 145, 144, 147, 144, 145, 144, 4073,
  144, 146, 144, 146, 144, 146, 144, 146, 144, 147, 144, 147, 144, 150, 144, 150, 144, 146, 144, 146, 144, 146, 144, 146,
  144, 147, 144, 147, 144, 156, 144, 156, 144, 146, 144, 146, 144, 146, 144, 146, 144, 147, 144, 147, 144, 150, 144, 150,
  144, 146, 144, 146, 144, 146, 144, 146, 144, 147, 144, 147, 144, 306016, 144, 4073, 144, 145, 144, 146, 144, 145, 144, 146,
  144, 145, 144, 150, 144, 145, 144, 150, 144, 145, 144, 146, 144, 145, 144, 146, 144, 145, 144, 154, 144, 145, 144, 154,
  144, 145, 144, 146, 144, 145, 144, 146, 144, 145, 144, 150, 144, 145, 144, 150, 144, 145, 144, 146, 144, 145, 144, 146,
  144, 145, 144, 176992, 144, 145, 144, 4073, 144, 146, 144, 146, 144, 146, 144, 146, 144, 150, 144, 150, 144, 150, 144, 150,
  144, 146, 144, 146, 144, 146, 144, 146, 144, 5225, 144, 5225, 144, 5225, 144, 5225, 144, 146, 144, 146, 144, 146, 144, 146,
  144, 150, 144, 150, 144, 150, 144, 150, 144, 146, 144, 146, 144, 146, 144, 146, 144, 5225, 144, 5225, 144, 5225, 144, 4073,
  153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154,
  153, 154, 153, 154, 153, 154, 153, 154, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413,
  6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 4073, 153, 155, 153, 156, 153, 155, 153, 156,
  153, 156, 153, 156, 153, 156, 153, 156, 153, 155, 153, 156, 153, 155, 153, 156, 153, 156, 153, 156, 153, 156, 153, 156,
  6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 5241, 5241, 6413, 6413, 5241, 5241, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413,
  6413, 6413, 5241, 5241, 6413, 6413, 5241, 4073, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154,
  153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 153, 154, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413,
  6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 5243, 5243, 5243, 5243, 6413, 6413, 6413, 6413, 5243, 5243, 5243, 4073,
  153, 155, 153, 159, 153, 155, 153, 5097, 153, 159, 153, 159, 153, 240482, 153, 5097, 153, 155, 153, 175970, 153, 155, 153, 5097,
  153, 5225, 153, 5225, 153, 5225, 153, 5097, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 5097, 6413, 6413, 5241, 5241, 6413, 6413, 5241, 5097,
  6413, 6413, 6413, 6413, 5243, 5243, 5243, 5097, 6413, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_28 : chkL 6 28672 L6_28 = true := by decide +kernel

theorem A6_28 : AllOK 6 0 29696 :=
  allOK_join 6 0 28672 29696 A6_27 (allOK_of 6 28672 29696 L6_28 (by decide +kernel) C6_28)

def L6_29 : List Nat := [
  118, 118, 119, 119, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 118, 118, 119, 119, 118, 118, 119, 119,
  119, 119, 119, 119, 119, 119, 119, 119, 127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 6265, 6265, 128, 128, 6265, 6265,
  127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 6265, 6265, 128, 128, 6265, 4073, 119, 119, 119, 119, 119, 119, 119, 119,
  119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119,
  128, 128, 146, 146, 128, 128, 146, 146, 128, 128, 6265, 6265, 128, 128, 6265, 6265, 128, 128, 146, 146, 128, 128, 146, 146,
  128, 128, 6265, 6265, 128, 128, 6265, 4073, 118, 118, 119, 119, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119,
  118, 118, 119, 119, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 127, 127, 127, 127, 127, 127, 127, 127,
  128, 128, 6265, 6265, 128, 128, 6265, 6265, 127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 6265, 6265, 128, 128, 6265, 4073,
  119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119,
  119, 119, 119, 119, 119, 119, 119, 119, 128, 128, 146, 146, 128, 128, 146, 146, 128, 128, 6265, 6265, 128, 128, 6265, 6265,
  128, 128, 146, 146, 128, 128, 146, 146, 128, 128, 6265, 6265, 128, 128, 6265, 4073, 127, 127, 127, 127, 127, 127, 127, 127,
  128, 128, 154, 154, 128, 128, 154, 154, 127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 154, 154, 128, 128, 154, 154,
  127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 6265, 6265, 128, 128, 6265, 6265, 127, 127, 127, 127, 127, 127, 127, 127,
  128, 128, 6265, 6265, 128, 128, 6265, 4073, 128, 128, 6393, 6393, 128, 128, 6393, 6393, 128, 128, 6393, 6393, 128, 128, 6393, 6393,
  128, 128, 6393, 6393, 128, 128, 6393, 6393, 128, 128, 6393, 6393, 128, 128, 6393, 6393, 128, 128, 6393, 6393, 128, 128, 6393, 6393,
  128, 128, 6265, 6265, 128, 128, 6265, 6265, 128, 128, 6393, 6393, 128, 128, 6393, 6393, 128, 128, 6265, 6265, 128, 128, 6265, 4073,
  127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 154, 154, 128, 128, 154, 154, 127, 127, 127, 127, 127, 127, 127, 127,
  128, 128, 154, 154, 128, 128, 154, 154, 127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 6265, 6265, 128, 128, 6265, 6265,
  127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 6265, 6265, 128, 128, 6265, 4073, 128, 128, 6393, 6393, 128, 128, 6393, 5097,
  128, 128, 6393, 6393, 128, 128, 6393, 5097, 128, 128, 6393, 6393, 128, 128, 6393, 5097, 128, 128, 6393, 6393, 128, 128, 6393, 5097,
  128, 128, 6393, 6393, 128, 128, 6393, 5097, 128, 128, 6265, 6265, 128, 128, 6265, 5097, 128, 128, 6393, 6393, 128, 128, 6393, 5097,
  128, 128, 6265, 6265, 128, 128, 6265, 4073, 145, 145, 146, 146, 145, 145, 146, 146, 145, 145, 154, 154, 145, 145, 154, 154,
  145, 145, 146, 146, 145, 145, 146, 146, 145, 145, 154, 154, 145, 145, 154, 154, 145, 145, 146, 146, 145, 145, 146, 146,
  145, 145, 6265, 6265, 145, 145, 6265, 6265, 145, 145, 146, 146, 145, 145, 146, 146, 145, 145, 6265, 6265, 145, 145, 6265, 4073,
  146, 146, 146, 146, 146, 146, 146, 146, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 146, 146, 146, 146, 146, 146, 146, 146,
  6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 146, 146, 146, 146, 146, 146, 146, 146, 6409, 6409, 6265, 6265, 6409, 6409, 6265, 6265,
  146, 146, 146, 146, 146, 146, 146, 146, 6409, 6409, 6265, 6265, 6409, 6409, 6265, 4073, 145, 145, 146, 146, 145, 145, 146, 146,
  145, 145, 154, 154, 145, 145, 154, 154, 145, 145, 146, 146, 145, 145, 146, 146, 145, 145, 154, 154, 145, 145, 154, 154,
  145, 145, 146, 146, 145, 145, 146, 146, 145, 145, 6265, 6265, 145, 145, 6265, 6265, 145, 145, 146, 146, 145, 145, 146, 146,
  145, 145, 6265, 6265, 145, 145, 6265, 4073, 146, 146, 146, 146, 146, 146, 146, 146, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 6409,
  146, 146, 146, 146, 146, 146, 146, 146, 6409, 5225, 6409, 5225, 6409, 5225, 6409, 5225, 146, 146, 146, 146, 146, 146, 146, 146,
  6409, 6409, 6265, 6265, 6409, 6409, 6265, 6265, 146, 146, 146, 146, 146, 146, 146, 146, 6409, 5225, 6265, 5225, 6409, 5225, 6265, 4073,
  154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154,
  154, 154, 154, 154, 154, 154, 154, 154, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6265, 6265, 6413, 6413, 6265, 6265,
  6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6265, 6265, 6413, 6413, 6265, 4073, 155, 155, 6393, 6393, 155, 155, 6393, 6393,
  6409, 6409, 6393, 6393, 6409, 6409, 6393, 6393, 155, 155, 6393, 6393, 155, 155, 6393, 6393, 6409, 6409, 6393, 6393, 6409, 6409, 6393, 6393,
  6413, 6413, 6393, 6393, 6413, 6413, 6393, 6393, 6409, 6409, 5241, 5241, 6409, 6409, 5241, 5241, 6413, 6413, 6393, 6393, 6413, 6413, 6393, 6393,
  6409, 6409, 5241, 5241, 6409, 6409, 5241, 4073, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154,
  154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413,
  6413, 6413, 6265, 6265, 6413, 6413, 6265, 6265, 6413, 6413, 6413, 6413, 5243, 5243, 5243, 5243, 6413, 6413, 6265, 6265, 5243, 5243, 6265, 4073,
  155, 155, 6393, 6393, 155, 155, 6393, 5097, 6409, 6409, 6393, 6393, 6409, 6409, 6393, 5097, 155, 155, 6393, 6393, 155, 155, 6393, 5097,
  6409, 5225, 6393, 5225, 6409, 5225, 6393, 5097, 6413, 6413, 6393, 6393, 6413, 6413, 6393, 5097, 6409, 6409, 5241, 5241, 6409, 6409, 5241, 5097,
  6413, 6413, 6393, 6393, 5243, 5243, 6393, 5097, 6409, 5225, 5241, 5225, 6409, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_29 : chkL 6 29696 L6_29 = true := by decide +kernel

theorem A6_29 : AllOK 6 0 30720 :=
  allOK_join 6 0 29696 30720 A6_28 (allOK_of 6 29696 30720 L6_29 (by decide +kernel) C6_29)

def L6_30 : List Nat := [
  120, 120, 120, 120, 123, 123, 123, 123, 120, 120, 120, 120, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123,
  123, 123, 123, 123, 123, 123, 123, 123, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129,
  132, 132, 132, 132, 6267, 6267, 6267, 6267, 132, 132, 132, 132, 6267, 6267, 6267, 4073, 120, 120, 120, 120, 123, 123, 123, 123,
  120, 120, 120, 120, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123,
  129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 132, 132, 132, 132, 6267, 6267, 6267, 6267,
  132, 132, 132, 132, 6267, 6267, 6267, 4073, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123,
  123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 132, 132, 132, 132, 150, 150, 150, 150,
  132, 132, 132, 132, 150, 150, 150, 150, 132, 132, 132, 132, 6267, 6267, 6267, 6267, 132, 132, 132, 132, 6267, 6267, 6267, 4073,
  123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123,
  123, 123, 123, 123, 123, 123, 123, 123, 132, 132, 132, 132, 150, 150, 150, 150, 132, 132, 132, 132, 150, 150, 150, 150,
  132, 132, 132, 132, 6267, 6267, 6267, 6267, 132, 132, 132, 132, 6267, 6267, 6267, 4073, 129, 129, 129, 129, 129, 129, 129, 129,
  129, 129, 129, 129, 129, 129, 129, 129, 132, 132, 132, 132, 156, 156, 156, 156, 132, 132, 132, 132, 156, 156, 156, 156,
  129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 132, 132, 132, 132, 6267, 6267, 6267, 6267,
  132, 132, 132, 132, 6267, 6267, 6267, 4073, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129,
  132, 132, 132, 132, 156, 156, 156, 156, 132, 132, 132, 132, 156, 156, 156, 156, 129, 129, 129, 129, 129, 129, 129, 129,
  129, 129, 129, 129, 129, 129, 129, 129, 132, 132, 132, 132, 6267, 6267, 6267, 6267, 132, 132, 132, 132, 6267, 6267, 6267, 4073,
  132, 132, 132, 132, 6395, 6395, 6395, 6395, 132, 132, 132, 132, 6395, 6395, 6395, 6395, 132, 132, 132, 132, 6395, 6395, 6395, 6395,
  132, 132, 132, 132, 6395, 6395, 6395, 6395, 132, 132, 132, 132, 6395, 6395, 6395, 6395, 132, 132, 132, 132, 6395, 6395, 6395, 6395,
  132, 132, 132, 132, 6267, 6267, 6267, 6267, 132, 132, 132, 132, 6267, 6267, 6267, 4073, 132, 132, 132, 132, 6395, 6395, 6395, 5097,
  132, 132, 132, 132, 6395, 6395, 6395, 5097, 132, 132, 132, 132, 6395, 6395, 6395, 5097, 132, 132, 132, 132, 6395, 6395, 6395, 5097,
  132, 132, 132, 132, 6395, 6395, 6395, 5097, 132, 132, 132, 132, 6395, 6395, 6395, 5097, 132, 132, 132, 132, 6267, 6267, 6267, 5097,
  132, 132, 132, 132, 6267, 6267, 6267, 4073, 147, 147, 147, 147, 150, 150, 150, 150, 147, 147, 147, 147, 150, 150, 150, 150,
  147, 147, 147, 147, 156, 156, 156, 156, 147, 147, 147, 147, 156, 156, 156, 156, 147, 147, 147, 147, 150, 150, 150, 150,
  147, 147, 147, 147, 150, 150, 150, 150, 147, 147, 147, 147, 6267, 6267, 6267, 6267, 147, 147, 147, 147, 6267, 6267, 6267, 4073,
  147, 147, 147, 147, 150, 150, 150, 150, 147, 147, 147, 147, 150, 150, 150, 150, 147, 147, 147, 147, 156, 156, 156, 156,
  147, 147, 147, 147, 156, 156, 156, 156, 147, 147, 147, 147, 150, 150, 150, 150, 147, 147, 147, 147, 150, 150, 150, 150,
  147, 147, 147, 147, 6267, 6267, 6267, 6267, 147, 147, 147, 147, 6267, 6267, 6267, 4073, 150, 150, 150, 150, 150, 150, 150, 150,
  150, 150, 150, 150, 150, 150, 150, 150, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411,
  150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 6411, 6411, 6411, 6411, 6267, 6267, 6267, 6267,
  6411, 6411, 6411, 6411, 6267, 6267, 6267, 4073, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150,
  6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 5225, 6411, 5225, 6411, 5225, 6411, 5225, 150, 150, 150, 150, 150, 150, 150, 150,
  150, 150, 150, 150, 150, 150, 150, 150, 6411, 6411, 6411, 6411, 6267, 6267, 6267, 6267, 6411, 5225, 6411, 5225, 6267, 5225, 6267, 4073,
  156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156,
  156, 156, 156, 156, 156, 156, 156, 156, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413,
  6413, 6413, 6413, 6413, 6267, 6267, 6267, 6267, 6413, 6413, 6413, 6413, 6267, 6267, 6267, 4073, 156, 156, 156, 156, 156, 156, 156, 156,
  156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156,
  6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 5241, 5241, 6413, 6413, 5241, 5241, 6413, 6413, 6413, 6413, 6267, 6267, 6267, 6267,
  6413, 6413, 5241, 5241, 6267, 6267, 5241, 4073, 159, 159, 159, 159, 6395, 6395, 6395, 6395, 159, 159, 159, 159, 6395, 6395, 6395, 6395,
  6411, 6411, 6411, 6411, 6395, 6395, 6395, 6395, 6411, 6411, 6411, 6411, 6395, 6395, 6395, 6395, 6413, 6413, 6413, 6413, 6395, 6395, 6395, 6395,
  6413, 6413, 6413, 6413, 6395, 6395, 6395, 6395, 6411, 6411, 6411, 6411, 5243, 5243, 5243, 5243, 6411, 6411, 6411, 6411, 5243, 5243, 5243, 4073,
  159, 159, 159, 159, 6395, 6395, 6395, 5097, 159, 159, 159, 159, 6395, 6395, 6395, 5097, 6411, 6411, 6411, 6411, 6395, 6395, 6395, 5097,
  6411, 5225, 6411, 5225, 6395, 5225, 6395, 5097, 6413, 6413, 6413, 6413, 6395, 6395, 6395, 5097, 6413, 6413, 5241, 5241, 6395, 6395, 5241, 5097,
  6411, 6411, 6411, 6411, 5243, 5243, 5243, 5097, 6411, 5225, 5241, 5225, 5243, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_30 : chkL 6 30720 L6_30 = true := by decide +kernel

theorem A6_30 : AllOK 6 0 31744 :=
  allOK_join 6 0 30720 31744 A6_29 (allOK_of 6 30720 31744 L6_30 (by decide +kernel) C6_30)

def L6_31 : List Nat := [
  121, 122, 122, 122, 124, 124, 125, 6121, 122, 122, 122, 122, 125, 131, 125, 6121, 124, 124, 125, 133, 124, 124, 125, 6121,
  125, 6249, 125, 6249, 125, 6249, 125, 6121, 130, 131, 130, 133, 130, 131, 130, 6121, 131, 131, 6265, 6265, 131, 131, 6265, 6121,
  133, 133, 133, 133, 6267, 6267, 6267, 6121, 134, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 122, 122, 122, 122, 125, 131, 125, 6121,
  122, 122, 122, 122, 125, 131, 125, 6121, 125, 149, 125, 149, 125, 158, 125, 6121, 125, 6249, 125, 6249, 125, 6249, 125, 6121,
  131, 131, 149, 149, 131, 131, 152, 6121, 131, 131, 6265, 6265, 131, 131, 6265, 6121, 134, 149, 149, 149, 6267, 6267, 6267, 6121,
  134, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 124, 124, 125, 133, 124, 124, 125, 6121, 125, 151, 125, 160, 125, 151, 125, 6121,
  124, 124, 125, 133, 124, 124, 125, 6121, 125, 6249, 125, 6249, 125, 6249, 125, 6121, 133, 133, 133, 133, 151, 151, 152, 6121,
  134, 151, 6265, 6265, 151, 151, 6265, 6121, 133, 133, 133, 133, 6267, 6267, 6267, 6121, 134, 6249, 6265, 6249, 6267, 6249, 6265, 4073,
  125, 6377, 125, 6377, 125, 6377, 125, 6121, 125, 6377, 125, 6377, 125, 6377, 125, 6121, 125, 6377, 125, 6377, 125, 6377, 125, 6121,
  125, 6249, 125, 6249, 125, 6249, 125, 6121, 134, 6377, 152, 6377, 152, 6377, 152, 6121, 134, 6377, 6265, 6377, 273508, 6377, 6265, 6121,
  134, 6377, 274404, 6377, 6267, 6377, 6267, 6121, 134, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 130, 131, 130, 133, 130, 131, 130, 6121,
  131, 131, 157, 160, 131, 131, 157, 6121, 133, 133, 133, 133, 157, 158, 157, 6121, 134, 6249, 157, 6249, 157, 6249, 157, 6121,
  130, 131, 130, 133, 130, 131, 130, 6121, 131, 131, 6265, 6265, 131, 131, 6265, 6121, 133, 133, 133, 133, 6267, 6267, 6267, 6121,
  134, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 131, 131, 6393, 6393, 131, 131, 6393, 6121, 131, 131, 6393, 6393, 131, 131, 6393, 6121,
  134, 158, 6393, 6393, 158, 158, 6393, 6121, 134, 6249, 6393, 6249, 280676, 6249, 6393, 6121, 131, 131, 6393, 6393, 131, 131, 6393, 6121,
  131, 131, 6265, 6265, 131, 131, 6265, 6121, 134, 282468, 6393, 6393, 6267, 6267, 6393, 6121, 134, 6249, 6265, 6249, 6267, 6249, 6265, 4073,
  133, 133, 133, 133, 6395, 6395, 6395, 6121, 134, 160, 160, 160, 6395, 6395, 6395, 6121, 133, 133, 133, 133, 6395, 6395, 6395, 6121,
  134, 6249, 209892, 6249, 6395, 6249, 6395, 6121, 133, 133, 133, 133, 6395, 6395, 6395, 6121, 134, 217956, 6265, 6265, 6395, 6395, 6265, 6121,
  133, 133, 133, 133, 6267, 6267, 6267, 6121, 134, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 134, 6377, 6393, 6377, 6395, 6377, 6393, 5097,
  134, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 134, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 134, 6249, 6393, 6249, 6395, 6249, 6393, 5097,
  134, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 134, 6377, 6265, 6377, 6395, 6377, 6265, 5097, 134, 6377, 6393, 6377, 6267, 6377, 6393, 5097,
  134, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 148, 149, 149, 149, 151, 151, 152, 6121, 148, 151, 157, 160, 151, 151, 157, 6121,
  148, 149, 149, 149, 157, 158, 157, 6121, 148, 6249, 157, 6249, 157, 6249, 157, 6121, 148, 149, 149, 149, 151, 151, 152, 6121,
  148, 151, 6265, 6265, 151, 151, 6265, 6121, 148, 149, 149, 149, 6267, 6267, 6267, 6121, 148, 6249, 6265, 6249, 6267, 6249, 6265, 4073,
  149, 149, 149, 149, 152, 158, 152, 6121, 6409, 6409, 6409, 6409, 6409, 6409, 6409, 6121, 149, 149, 149, 149, 158, 158, 288740, 6121,
  6409, 6249, 6409, 6249, 6409, 6249, 6409, 6121, 149, 149, 149, 149, 152, 289636, 152, 6121, 6409, 6409, 6265, 6265, 6409, 6409, 6265, 6121,
  149, 149, 149, 149, 6267, 6267, 6267, 6121, 6409, 6249, 6265, 6249, 6409, 6249, 6265, 4073, 151, 151, 152, 160, 151, 151, 152, 6121,
  151, 151, 160, 160, 151, 151, 231396, 6121, 6411, 6411, 6411, 6411, 6411, 6411, 6411, 6121, 6411, 6249, 6411, 6249, 6411, 6249, 6411, 6121,
  151, 151, 152, 160612, 151, 151, 152, 6121, 151, 151, 6265, 6265, 151, 151, 6265, 6121, 6411, 6411, 6411, 6411, 6267, 6267, 6267, 6121,
  6411, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 152, 6377, 152, 6377, 152, 6377, 152, 6121, 6409, 6377, 6409, 6377, 6409, 6377, 6409, 6121,
  6411, 6377, 6411, 6377, 6411, 6377, 6411, 6121, 6409, 5225, 6409, 5225, 6409, 5225, 6409, 6121, 152, 6377, 152, 6377, 152, 6377, 152, 6121,
  6409, 6377, 6265, 6377, 6409, 6377, 6265, 6121, 6411, 6377, 6411, 6377, 6267, 6377, 6267, 6121, 6409, 5225, 6265, 5225, 6409, 5225, 6265, 4073,
  157, 158, 157, 160, 157, 158, 157, 6121, 157, 160, 157, 160, 157, 232292, 157, 6121, 157, 158, 157, 167780, 157, 158, 157, 6121,
  157, 6249, 157, 6249, 157, 6249, 157, 6121, 6413, 6413, 6413, 6413, 6413, 6413, 6413, 6121, 6413, 6413, 6265, 6265, 6413, 6413, 6265, 6121,
  6413, 6413, 6413, 6413, 6267, 6267, 6267, 6121, 6413, 6249, 6265, 6249, 6267, 6249, 6265, 4073, 158, 158, 6393, 6393, 158, 158, 6393, 6121,
  6409, 6409, 6393, 6393, 6409, 6409, 6393, 6121, 158, 158, 6393, 6393, 158, 158, 6393, 6121, 6409, 6249, 6393, 6249, 6409, 6249, 6393, 6121,
  6413, 6413, 6393, 6393, 6413, 6413, 6393, 6121, 6409, 6409, 5241, 5241, 6409, 6409, 5241, 6121, 6413, 6413, 6393, 6393, 6267, 6267, 6393, 6121,
  6409, 6249, 5241, 6249, 6409, 6249, 5241, 4073, 160, 160, 160, 160, 6395, 6395, 6395, 6121, 160, 160, 160, 160, 6395, 6395, 6395, 6121,
  6411, 6411, 6411, 6411, 6395, 6395, 6395, 6121, 6411, 6249, 6411, 6249, 6395, 6249, 6395, 6121, 6413, 6413, 6413, 6413, 6395, 6395, 6395, 6121,
  6413, 6413, 6265, 6265, 6395, 6395, 6265, 6121, 6411, 6411, 6411, 6411, 5243, 5243, 5243, 6121, 6411, 6249, 6265, 6249, 5243, 6249, 6265, 4073,
  161, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 6409, 6377, 6393, 6377, 6409, 6377, 6393, 5097, 6411, 6377, 6393, 6377, 6395, 6377, 6393, 5097,
  6409, 5225, 6393, 5225, 6409, 5225, 6393, 5097, 6413, 6377, 6393, 6377, 6395, 6377, 6393, 5097, 6409, 6377, 5241, 6377, 6409, 6377, 5241, 5097,
  6411, 6377, 6393, 6377, 5243, 6377, 6393, 5097, 6409, 5225, 5241, 5225, 6409, 5225, 5241, 4073]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem C6_31 : chkL 6 31744 L6_31 = true := by decide +kernel

theorem A6_31 : AllOK 6 0 32768 :=
  allOK_join 6 0 31744 32768 A6_30 (allOK_of 6 31744 32768 L6_31 (by decide +kernel) C6_31)

theorem rt : rightTo 6 3 T = true := by
  unfold rightTo
  rw [List.all_eq_true]
  intro k hk
  have hk6 := List.mem_range.mp hk
  dsimp only
  rw [List.all_eq_true]
  intro m hm
  have hm' := List.mem_range.mp hm
  have hall : AllOK (k + 1) 0 (2 ^ ((k + 1) * (k + 1 - 1) / 2)) := by
    interval_cases k
    · exact A1
    · exact A2
    · exact A3
    · exact A4
    · exact A5
    · exact A6_31
  obtain ⟨e, he⟩ := hall m (Nat.zero_le _) hm'
  exact okCert_spec (k + 1) m e (by omega) he

end PEqualNP.Outside.L_lib_7447_aux

theorem PEqualNP.Outside.L_lib_7447 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 50, PEqualNP.UniformTemplate.Rule.prev 51, PEqualNP.UniformTemplate.Rule.prev 52, PEqualNP.UniformTemplate.Rule.prev 56, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 7 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 19 8, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 21, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 6 2, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 6 3, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.and 27 9, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.and 23 29, PEqualNP.UniformTemplate.Rule.and 21 5, PEqualNP.UniformTemplate.Rule.or 2 31, PEqualNP.UniformTemplate.Rule.or 32 30, PEqualNP.UniformTemplate.Rule.and 25 9, PEqualNP.UniformTemplate.Rule.ex 3 34, PEqualNP.UniformTemplate.Rule.and 23 35, PEqualNP.UniformTemplate.Rule.and 21 23, PEqualNP.UniformTemplate.Rule.and 37 8, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 39 36, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 33 41, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 40 43, PEqualNP.UniformTemplate.Rule.or 42 44, PEqualNP.UniformTemplate.Rule.ex 2 45, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.not 47, PEqualNP.UniformTemplate.Rule.and 17 48, PEqualNP.UniformTemplate.Rule.or 1 49, PEqualNP.UniformTemplate.Rule.and 33 47, PEqualNP.UniformTemplate.Rule.and 40 47, PEqualNP.UniformTemplate.Rule.and 5 40, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.ex 1 54, PEqualNP.UniformTemplate.Rule.or 4 55, PEqualNP.UniformTemplate.Rule.not 56]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  PEqualNP.UniformTemplate.rightTo 6 3 T = true)) := by
  dsimp only
  exact ⟨by decide, PEqualNP.Outside.L_lib_7447_aux.rt⟩
