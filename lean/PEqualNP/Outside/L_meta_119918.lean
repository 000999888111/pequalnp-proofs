import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119918

open PEqualNP.UniformTemplate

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

def enc (n d1 d2 d3 d4 : Nat) : Nat := d1 + n * (d2 + n * (d3 + n * d4))

theorem low (n d X : Nat) (h : d < n) : (d + n * X) % n = d := by
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt h

theorem high (n d X : Nat) (h : d < n) : (d + n * X) / n = X := by
  have hn : 0 < n := by omega
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h, Nat.zero_add]

theorem dig_lt (n t a : Nat) (hn : 0 < n) : dig n t a < n := by
  unfold dig
  exact Nat.mod_lt _ hn

theorem dig1 (n t : Nat) : dig n t 1 = t % n := by
  unfold dig
  simp

theorem dig2 (n t : Nat) : dig n t 2 = t / n % n := by
  unfold dig
  simp

theorem dig3 (n t : Nat) : dig n t 3 = t / n / n % n := by
  show t / n ^ 2 % n = _
  rw [Nat.div_div_eq_div_mul, Nat.pow_two]

theorem dig4 (n t : Nat) : dig n t 4 = t / n / n / n % n := by
  have e : n ^ 3 = n * (n * n) := by ring
  show t / n ^ 3 % n = _
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, e]

theorem dig_enc1 (n d1 d2 d3 d4 : Nat) (h1 : d1 < n) : dig n (enc n d1 d2 d3 d4) 1 = d1 := by
  rw [dig1]
  exact low n d1 _ h1

theorem dig_enc2 (n d1 d2 d3 d4 : Nat) (h1 : d1 < n) (h2 : d2 < n) : dig n (enc n d1 d2 d3 d4) 2 = d2 := by
  rw [dig2]
  unfold enc
  rw [high n d1 _ h1]
  exact low n d2 _ h2

theorem dig_enc3 (n d1 d2 d3 d4 : Nat) (h1 : d1 < n) (h2 : d2 < n) (h3 : d3 < n) :
    dig n (enc n d1 d2 d3 d4) 3 = d3 := by
  rw [dig3]
  unfold enc
  rw [high n d1 _ h1, high n d2 _ h2]
  exact low n d3 _ h3

theorem dig_enc4 (n d1 d2 d3 d4 : Nat) (h1 : d1 < n) (h2 : d2 < n) (h3 : d3 < n) (h4 : d4 < n) :
    dig n (enc n d1 d2 d3 d4) 4 = d4 := by
  rw [dig4]
  unfold enc
  rw [high n d1 _ h1, high n d2 _ h2, high n d3 _ h3]
  exact Nat.mod_eq_of_lt h4

theorem enc_lt (n d1 d2 d3 d4 : Nat) (h1 : d1 < n) (h2 : d2 < n) (h3 : d3 < n) (h4 : d4 < n) :
    enc n d1 d2 d3 d4 < n ^ 4 := by
  have e : n ^ 4 = n * (n * (n * n)) := by ring
  rw [e]
  unfold enc
  have a1 : n * (d4 + 1) ≤ n * n := Nat.mul_le_mul_left n h4
  rw [Nat.mul_succ] at a1
  have a2 : n * (d3 + n * d4 + 1) ≤ n * (n * n) := Nat.mul_le_mul_left n (by omega)
  rw [Nat.mul_succ] at a2
  have a3 : n * (d2 + n * (d3 + n * d4) + 1) ≤ n * (n * (n * n)) := Nat.mul_le_mul_left n (by omega)
  rw [Nat.mul_succ] at a3
  omega

theorem enc_surj (n t : Nat) (hn : 0 < n) (ht : t < n ^ 4) :
    ∃ d1 d2 d3 d4, d1 < n ∧ d2 < n ∧ d3 < n ∧ d4 < n ∧ t = enc n d1 d2 d3 d4 := by
  have e : n ^ 4 = n * (n * (n * n)) := by ring
  rw [e] at ht
  have q1 : t / n < n * (n * n) := Nat.div_lt_of_lt_mul ht
  have q2 : t / n / n < n * n := Nat.div_lt_of_lt_mul q1
  have q3 : t / n / n / n < n := Nat.div_lt_of_lt_mul q2
  refine ⟨t % n, t / n % n, t / n / n % n, t / n / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, Nat.mod_lt _ hn,
    q3, ?_⟩
  unfold enc
  rw [Nat.mod_add_div (t / n / n) n, Nat.mod_add_div (t / n) n, Nat.mod_add_div t n]

theorem setDig_enc1 (n d1 d2 d3 d4 v : Nat) (h1 : d1 < n) :
    setDig n (enc n d1 d2 d3 d4) 1 v = enc n v d2 d3 d4 := by
  have e1 : enc n d1 d2 d3 d4 = enc n 0 d2 d3 d4 + d1 * n ^ 0 := by unfold enc; ring
  have e2 : enc n v d2 d3 d4 = enc n 0 d2 d3 d4 + v * n ^ 0 := by unfold enc; ring
  show enc n d1 d2 d3 d4 - dig n (enc n d1 d2 d3 d4) 1 * n ^ 0 + v * n ^ 0 = _
  rw [dig_enc1 n d1 d2 d3 d4 h1, e1, Nat.add_sub_cancel]
  exact e2.symm

theorem setDig_enc2 (n d1 d2 d3 d4 v : Nat) (h1 : d1 < n) (h2 : d2 < n) :
    setDig n (enc n d1 d2 d3 d4) 2 v = enc n d1 v d3 d4 := by
  have e1 : enc n d1 d2 d3 d4 = enc n d1 0 d3 d4 + d2 * n ^ 1 := by unfold enc; ring
  have e2 : enc n d1 v d3 d4 = enc n d1 0 d3 d4 + v * n ^ 1 := by unfold enc; ring
  show enc n d1 d2 d3 d4 - dig n (enc n d1 d2 d3 d4) 2 * n ^ 1 + v * n ^ 1 = _
  rw [dig_enc2 n d1 d2 d3 d4 h1 h2, e1, Nat.add_sub_cancel]
  exact e2.symm

theorem setDig_enc3 (n d1 d2 d3 d4 v : Nat) (h1 : d1 < n) (h2 : d2 < n) (h3 : d3 < n) :
    setDig n (enc n d1 d2 d3 d4) 3 v = enc n d1 d2 v d4 := by
  have e1 : enc n d1 d2 d3 d4 = enc n d1 d2 0 d4 + d3 * n ^ 2 := by unfold enc; ring
  have e2 : enc n d1 d2 v d4 = enc n d1 d2 0 d4 + v * n ^ 2 := by unfold enc; ring
  show enc n d1 d2 d3 d4 - dig n (enc n d1 d2 d3 d4) 3 * n ^ 2 + v * n ^ 2 = _
  rw [dig_enc3 n d1 d2 d3 d4 h1 h2 h3, e1, Nat.add_sub_cancel]
  exact e2.symm

theorem setDig_enc4 (n d1 d2 d3 d4 v : Nat) (h1 : d1 < n) (h2 : d2 < n) (h3 : d3 < n) (h4 : d4 < n) :
    setDig n (enc n d1 d2 d3 d4) 4 v = enc n d1 d2 d3 v := by
  have e1 : enc n d1 d2 d3 d4 = enc n d1 d2 d3 0 + d4 * n ^ 3 := by unfold enc; ring
  have e2 : enc n d1 d2 d3 v = enc n d1 d2 d3 0 + v * n ^ 3 := by unfold enc; ring
  show enc n d1 d2 d3 d4 - dig n (enc n d1 d2 d3 d4) 4 * n ^ 3 + v * n ^ 3 = _
  rw [dig_enc4 n d1 d2 d3 d4 h1 h2 h3 h4, e1, Nat.add_sub_cancel]
  exact e2.symm

def mk4 (n : Nat) (s : Nat → Nat → Nat → Nat → Bool) : Nat :=
  maskOf (n ^ 4) (fun t => s (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4))

theorem mk4_bit (n : Nat) (s : Nat → Nat → Nat → Nat → Bool) (d1 d2 d3 d4 : Nat)
    (h1 : d1 < n) (h2 : d2 < n) (h3 : d3 < n) (h4 : d4 < n) :
    (mk4 n s).testBit (enc n d1 d2 d3 d4) = s d1 d2 d3 d4 := by
  unfold mk4
  rw [testBit_maskOf, dig_enc1 n d1 d2 d3 d4 h1, dig_enc2 n d1 d2 d3 d4 h1 h2, dig_enc3 n d1 d2 d3 d4 h1 h2 h3,
    dig_enc4 n d1 d2 d3 d4 h1 h2 h3 h4]
  simp [enc_lt n d1 d2 d3 d4 h1 h2 h3 h4]

theorem mk4_congr (n : Nat) (hn : 0 < n) (s s' : Nat → Nat → Nat → Nat → Bool)
    (h : ∀ d1 d2 d3 d4, d1 < n → d2 < n → d3 < n → d4 < n → s d1 d2 d3 d4 = s' d1 d2 d3 d4) :
    mk4 n s = mk4 n s' := by
  unfold mk4
  apply maskOf_congr
  intro t _
  exact h _ _ _ _ (dig_lt n t 1 hn) (dig_lt n t 2 hn) (dig_lt n t 3 hn) (dig_lt n t 4 hn)

theorem mk4_ex1 (n : Nat) (hn : 0 < n) (s : Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 4) (fun t => (List.range n).any fun v => (mk4 n s).testBit (setDig n t 1 v)) =
      mk4 n (fun _ d2 d3 d4 => (List.range n).any fun v => s v d2 d3 d4) := by
  show _ = maskOf (n ^ 4) _
  apply maskOf_congr
  intro t ht
  obtain ⟨d1, d2, d3, d4, h1, h2, h3, h4, rfl⟩ := enc_surj n t hn ht
  show ((List.range n).any fun v => (mk4 n s).testBit (setDig n (enc n d1 d2 d3 d4) 1 v)) =
    ((List.range n).any fun v => s v (dig n (enc n d1 d2 d3 d4) 2) (dig n (enc n d1 d2 d3 d4) 3)
      (dig n (enc n d1 d2 d3 d4) 4))
  rw [dig_enc2 n d1 d2 d3 d4 h1 h2, dig_enc3 n d1 d2 d3 d4 h1 h2 h3, dig_enc4 n d1 d2 d3 d4 h1 h2 h3 h4]
  apply any_range_congr
  intro v hv
  rw [setDig_enc1 n d1 d2 d3 d4 v h1, mk4_bit n s v d2 d3 d4 hv h2 h3 h4]

theorem mk4_ex2 (n : Nat) (hn : 0 < n) (s : Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 4) (fun t => (List.range n).any fun v => (mk4 n s).testBit (setDig n t 2 v)) =
      mk4 n (fun d1 _ d3 d4 => (List.range n).any fun v => s d1 v d3 d4) := by
  show _ = maskOf (n ^ 4) _
  apply maskOf_congr
  intro t ht
  obtain ⟨d1, d2, d3, d4, h1, h2, h3, h4, rfl⟩ := enc_surj n t hn ht
  show ((List.range n).any fun v => (mk4 n s).testBit (setDig n (enc n d1 d2 d3 d4) 2 v)) =
    ((List.range n).any fun v => s (dig n (enc n d1 d2 d3 d4) 1) v (dig n (enc n d1 d2 d3 d4) 3)
      (dig n (enc n d1 d2 d3 d4) 4))
  rw [dig_enc1 n d1 d2 d3 d4 h1, dig_enc3 n d1 d2 d3 d4 h1 h2 h3, dig_enc4 n d1 d2 d3 d4 h1 h2 h3 h4]
  apply any_range_congr
  intro v hv
  rw [setDig_enc2 n d1 d2 d3 d4 v h1 h2, mk4_bit n s d1 v d3 d4 h1 hv h3 h4]

theorem mk4_ex3 (n : Nat) (hn : 0 < n) (s : Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 4) (fun t => (List.range n).any fun v => (mk4 n s).testBit (setDig n t 3 v)) =
      mk4 n (fun d1 d2 _ d4 => (List.range n).any fun v => s d1 d2 v d4) := by
  show _ = maskOf (n ^ 4) _
  apply maskOf_congr
  intro t ht
  obtain ⟨d1, d2, d3, d4, h1, h2, h3, h4, rfl⟩ := enc_surj n t hn ht
  show ((List.range n).any fun v => (mk4 n s).testBit (setDig n (enc n d1 d2 d3 d4) 3 v)) =
    ((List.range n).any fun v => s (dig n (enc n d1 d2 d3 d4) 1) (dig n (enc n d1 d2 d3 d4) 2) v
      (dig n (enc n d1 d2 d3 d4) 4))
  rw [dig_enc1 n d1 d2 d3 d4 h1, dig_enc2 n d1 d2 d3 d4 h1 h2, dig_enc4 n d1 d2 d3 d4 h1 h2 h3 h4]
  apply any_range_congr
  intro v hv
  rw [setDig_enc3 n d1 d2 d3 d4 v h1 h2 h3, mk4_bit n s d1 d2 v d4 h1 h2 hv h4]

theorem mk4_ex4 (n : Nat) (hn : 0 < n) (s : Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 4) (fun t => (List.range n).any fun v => (mk4 n s).testBit (setDig n t 4 v)) =
      mk4 n (fun d1 d2 d3 _ => (List.range n).any fun v => s d1 d2 d3 v) := by
  show _ = maskOf (n ^ 4) _
  apply maskOf_congr
  intro t ht
  obtain ⟨d1, d2, d3, d4, h1, h2, h3, h4, rfl⟩ := enc_surj n t hn ht
  show ((List.range n).any fun v => (mk4 n s).testBit (setDig n (enc n d1 d2 d3 d4) 4 v)) =
    ((List.range n).any fun v => s (dig n (enc n d1 d2 d3 d4) 1) (dig n (enc n d1 d2 d3 d4) 2)
      (dig n (enc n d1 d2 d3 d4) 3) v)
  rw [dig_enc1 n d1 d2 d3 d4 h1, dig_enc2 n d1 d2 d3 d4 h1 h2, dig_enc3 n d1 d2 d3 d4 h1 h2 h3]
  apply any_range_congr
  intro v hv
  rw [setDig_enc4 n d1 d2 d3 d4 v h1 h2 h3 h4, mk4_bit n s d1 d2 d3 v h1 h2 h3 hv]

theorem mk4_const (n : Nat) (hn : 0 < n) (b : Bool) : (mk4 n (fun _ _ _ _ => b) == 2 ^ (n ^ 4) - 1) = b := by
  unfold mk4
  cases b with
  | true => exact (maskOf_full _ _).mpr (fun _ _ => rfl)
  | false =>
    rw [Bool.eq_false_iff]
    intro h
    have h0 : 0 < n ^ 4 := Nat.pow_pos hn
    exact Bool.noConfusion ((maskOf_full _ _).mp h 0 h0)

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

theorem wf_append (r d : Nat) (o : Bool) : ∀ (A B : List Rule) (j : Nat),
    wfAux r d o j (A ++ B) = (wfAux r d o j A && wfAux r d o (j + A.length) B) := by
  intro A
  induction A with
  | nil => intro B j; simp [wfAux]
  | cons a A ih =>
    intro B j
    have e : j + (a :: A).length = j + 1 + A.length := by simp; omega
    rw [e, List.cons_append]
    simp only [wfAux, ih, Bool.and_assoc]

def Good (c : Nat → List Rule) (L : Nat) (s : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Prop :=
  1 ≤ L ∧ (∀ off, (c off).length = L) ∧ (∀ d off, wfAux 4 d false off (c off) = true) ∧
  (∀ n m prv cur, 0 < n → getRel (run n 4 m prv (c (List.length cur)) cur) (cur.length + L) = mk4 n (s n m))

theorem good_atom (rl : Rule) (s : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (hw : ∀ d off, wfAux 4 d false off [rl] = true)
    (hs : ∀ n m prv cur, evalRule n 4 m prv cur rl = mk4 n (s n m)) :
    Good (fun _ => [rl]) 1 s := by
  refine ⟨le_refl 1, fun _ => rfl, hw, ?_⟩
  intro n m prv cur _
  show getRel (run n 4 m prv [rl] cur) (cur.length + 1) = _
  rw [run_one, getRel_last _ _ _ rfl, hs n m prv cur]

def cBin (op : Nat → Nat → Rule) (c1 c2 : Nat → List Rule) : Nat → List Rule := fun off =>
  c1 off ++ c2 (off + (c1 off).length) ++
    [op (off + (c1 off).length) (off + (c1 off).length + (c2 (off + (c1 off).length)).length)]

def cUn (op : Nat → Rule) (c1 : Nat → List Rule) : Nat → List Rule := fun off =>
  c1 off ++ [op (off + (c1 off).length)]

theorem good_bin (op : Nat → Nat → Rule) (f : Nat → Nat → Nat) (b : Bool → Bool → Bool)
    (hw : ∀ d j i k, 1 ≤ i → i ≤ j → 1 ≤ k → k ≤ j → wfAux 4 d false j [op i k] = true)
    (he : ∀ n m prv cur i k, evalRule n 4 m prv cur (op i k) = f (getRel cur i) (getRel cur k))
    (hf : ∀ n s1 s2, f (mk4 n s1) (mk4 n s2) = mk4 n (fun d1 d2 d3 d4 => b (s1 d1 d2 d3 d4) (s2 d1 d2 d3 d4)))
    (c1 c2 : Nat → List Rule) (L1 L2 : Nat) (s1 s2 : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h1 : Good c1 L1 s1) (h2 : Good c2 L2 s2) :
    Good (cBin op c1 c2) (L1 + L2 + 1)
      (fun n m d1 d2 d3 d4 => b (s1 n m d1 d2 d3 d4) (s2 n m d1 d2 d3 d4)) := by
  obtain ⟨p1, l1, w1, e1⟩ := h1
  obtain ⟨p2, l2, w2, e2⟩ := h2
  have hc : ∀ off, cBin op c1 c2 off =
      c1 off ++ c2 (off + L1) ++ [op (off + L1) (off + L1 + L2)] := by
    intro off
    unfold cBin
    rw [l1, l2]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro off
    rw [hc]
    simp [l1, l2]
    omega
  · intro d off
    rw [hc, wf_append, wf_append, w1, l1, w2, List.length_append, l1, l2]
    exact hw d _ _ _ (by omega) (by omega) (by omega) (by omega)
  · intro n m prv cur hn
    rw [hc, run_append, run_append, run_one]
    have len1 : (run n 4 m prv (c1 cur.length) cur).length = cur.length + L1 := by
      rw [run_length, l1]
    have v1 := e1 n m prv cur hn
    have v2 := e2 n m prv (run n 4 m prv (c1 cur.length) cur) hn
    rw [len1] at v2
    have len2 : (run n 4 m prv (c2 (cur.length + L1)) (run n 4 m prv (c1 cur.length) cur)).length =
        cur.length + L1 + L2 := by
      rw [run_length, len1, l2]
    have v1' : getRel (run n 4 m prv (c2 (cur.length + L1)) (run n 4 m prv (c1 cur.length) cur))
        (cur.length + L1) = mk4 n (s1 n m) := by
      rw [run_keep n 4 m prv _ _ _ (by omega) (by omega), v1]
    rw [getRel_last _ _ _ (by omega), he, v1', v2, hf]

theorem good_un (op : Nat → Rule) (f : Nat → Nat → Nat)
    (b : Nat → (Nat → Nat → Nat → Nat → Bool) → Nat → Nat → Nat → Nat → Bool)
    (hw : ∀ d j i, 1 ≤ i → i ≤ j → wfAux 4 d false j [op i] = true)
    (he : ∀ n m prv cur i, evalRule n 4 m prv cur (op i) = f n (getRel cur i))
    (hf : ∀ n s, 0 < n → f n (mk4 n s) = mk4 n (b n s))
    (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h1 : Good c1 L1 s1) :
    Good (cUn op c1) (L1 + 1) (fun n m => b n (s1 n m)) := by
  obtain ⟨p1, l1, w1, e1⟩ := h1
  have hc : ∀ off, cUn op c1 off = c1 off ++ [op (off + L1)] := by
    intro off
    unfold cUn
    rw [l1]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro off
    rw [hc]
    simp [l1]
  · intro d off
    rw [hc, wf_append, w1, l1]
    exact hw d _ _ (by omega) (by omega)
  · intro n m prv cur hn
    rw [hc, run_append, run_one]
    have len1 : (run n 4 m prv (c1 cur.length) cur).length = cur.length + L1 := by
      rw [run_length, l1]
    have v1 := e1 n m prv cur hn
    rw [getRel_last _ _ _ (by omega), he, v1, hf n _ hn]

def cAnd : (Nat → List Rule) → (Nat → List Rule) → Nat → List Rule := cBin Rule.and
def cNot : (Nat → List Rule) → Nat → List Rule := cUn Rule.not
def cEx (a : Nat) : (Nat → List Rule) → Nat → List Rule := cUn (Rule.ex a)

theorem good_and (c1 c2 : Nat → List Rule) (L1 L2 : Nat) (s1 s2 : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h1 : Good c1 L1 s1) (h2 : Good c2 L2 s2) :
    Good (cAnd c1 c2) (L1 + L2 + 1) (fun n m d1 d2 d3 d4 => s1 n m d1 d2 d3 d4 && s2 n m d1 d2 d3 d4) := by
  refine good_bin Rule.and (fun x y => x &&& y) (fun x y => x && y) ?_ ?_ ?_ c1 c2 L1 L2 s1 s2 h1 h2
  · intro d j i k h1 h2 h3 h4
    simp [wfAux, h1, h2, h3, h4]
  · intro n m prv cur i k
    rfl
  · intro n s1 s2
    exact maskOf_and _ _ _

theorem good_not (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h1 : Good c1 L1 s1) :
    Good (cNot c1) (L1 + 1) (fun n m d1 d2 d3 d4 => !s1 n m d1 d2 d3 d4) := by
  refine good_un Rule.not (fun n x => (2 ^ (n ^ 4) - 1) ^^^ x) (fun _ s d1 d2 d3 d4 => !s d1 d2 d3 d4)
    ?_ ?_ ?_ c1 L1 s1 h1
  · intro d j i h1 h2
    simp [wfAux, h1, h2]
  · intro n m prv cur i
    rfl
  · intro n s _
    exact maskOf_not _ _

theorem good_ex1 (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h1 : Good c1 L1 s1) :
    Good (cEx 1 c1) (L1 + 1) (fun n m _ d2 d3 d4 => (List.range n).any fun v => s1 n m v d2 d3 d4) := by
  refine good_un (Rule.ex 1)
    (fun n x => maskOf (n ^ 4) (fun t => (List.range n).any fun v => x.testBit (setDig n t 1 v)))
    (fun n s _ d2 d3 d4 => (List.range n).any fun v => s v d2 d3 d4) ?_ ?_ ?_ c1 L1 s1 h1
  · intro d j i h1 h2
    simp [wfAux, h1, h2]
  · intro n m prv cur i
    rfl
  · intro n s hn
    exact mk4_ex1 n hn s

theorem good_ex2 (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h1 : Good c1 L1 s1) :
    Good (cEx 2 c1) (L1 + 1) (fun n m d1 _ d3 d4 => (List.range n).any fun v => s1 n m d1 v d3 d4) := by
  refine good_un (Rule.ex 2)
    (fun n x => maskOf (n ^ 4) (fun t => (List.range n).any fun v => x.testBit (setDig n t 2 v)))
    (fun n s d1 _ d3 d4 => (List.range n).any fun v => s d1 v d3 d4) ?_ ?_ ?_ c1 L1 s1 h1
  · intro d j i h1 h2
    simp [wfAux, h1, h2]
  · intro n m prv cur i
    rfl
  · intro n s hn
    exact mk4_ex2 n hn s

theorem good_ex3 (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h1 : Good c1 L1 s1) :
    Good (cEx 3 c1) (L1 + 1) (fun n m d1 d2 _ d4 => (List.range n).any fun v => s1 n m d1 d2 v d4) := by
  refine good_un (Rule.ex 3)
    (fun n x => maskOf (n ^ 4) (fun t => (List.range n).any fun v => x.testBit (setDig n t 3 v)))
    (fun n s d1 d2 _ d4 => (List.range n).any fun v => s d1 d2 v d4) ?_ ?_ ?_ c1 L1 s1 h1
  · intro d j i h1 h2
    simp [wfAux, h1, h2]
  · intro n m prv cur i
    rfl
  · intro n s hn
    exact mk4_ex3 n hn s

theorem good_ex4 (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h1 : Good c1 L1 s1) :
    Good (cEx 4 c1) (L1 + 1) (fun n m d1 d2 d3 _ => (List.range n).any fun v => s1 n m d1 d2 d3 v) := by
  refine good_un (Rule.ex 4)
    (fun n x => maskOf (n ^ 4) (fun t => (List.range n).any fun v => x.testBit (setDig n t 4 v)))
    (fun n s d1 d2 d3 _ => (List.range n).any fun v => s d1 d2 d3 v) ?_ ?_ ?_ c1 L1 s1 h1
  · intro d j i h1 h2
    simp [wfAux, h1, h2]
  · intro n m prv cur i
    rfl
  · intro n s hn
    exact mk4_ex4 n hn s

theorem good_E12 : Good (fun _ => [Rule.E 1 2]) 1 (fun _ m d1 d2 _ _ => adj m d1 d2) :=
  good_atom _ _ (by intro d off; simp [wfAux]) (by intro n m prv cur; rfl)

theorem good_E13 : Good (fun _ => [Rule.E 1 3]) 1 (fun _ m d1 _ d3 _ => adj m d1 d3) :=
  good_atom _ _ (by intro d off; simp [wfAux]) (by intro n m prv cur; rfl)

theorem good_E14 : Good (fun _ => [Rule.E 1 4]) 1 (fun _ m d1 _ _ d4 => adj m d1 d4) :=
  good_atom _ _ (by intro d off; simp [wfAux]) (by intro n m prv cur; rfl)

theorem good_E23 : Good (fun _ => [Rule.E 2 3]) 1 (fun _ m _ d2 d3 _ => adj m d2 d3) :=
  good_atom _ _ (by intro d off; simp [wfAux]) (by intro n m prv cur; rfl)

theorem good_E34 : Good (fun _ => [Rule.E 3 4]) 1 (fun _ m _ _ d3 d4 => adj m d3 d4) :=
  good_atom _ _ (by intro d off; simp [wfAux]) (by intro n m prv cur; rfl)

theorem good_E42 : Good (fun _ => [Rule.E 4 2]) 1 (fun _ m _ d2 _ d4 => adj m d4 d2) :=
  good_atom _ _ (by intro d off; simp [wfAux]) (by intro n m prv cur; rfl)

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

theorem good_wf (c : Nat → List Rule) (L : Nat) (s : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h : Good c L s) : WellFormed 4 false (c 0) = true := by
  obtain ⟨p, l, w, e⟩ := h
  unfold WellFormed
  rw [w, Bool.and_true]
  have h1 : (c 0).length = L := l 0
  cases hc : c 0 with
  | nil =>
    rw [hc] at h1
    simp at h1
    omega
  | cons a b => rfl

theorem good_answer (c : Nat → List Rule) (L : Nat) (s : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h : Good c L s) (n m : Nat) (hn : 0 < n) :
    answer n 4 m (c 0) = (mk4 n (s n m) == 2 ^ (n ^ 4) - 1) := by
  obtain ⟨p, l, w, e⟩ := h
  have hpos : 0 < (c 0).length * n ^ 4 := Nat.mul_pos (by rw [l]; omega) (Nat.pow_pos hn)
  obtain ⟨K, hK⟩ : ∃ K, (c 0).length * n ^ 4 = K + 1 := ⟨(c 0).length * n ^ 4 - 1, by omega⟩
  have h1 := e n m (iter n 4 m (c 0) K ((c 0).map fun _ => 0)) [] hn
  simp only [List.length_nil, Nat.zero_add] at h1
  show (getRel (iter n 4 m (c 0) ((c 0).length * n ^ 4) ((c 0).map fun _ => 0)) (c 0).length ==
    2 ^ (n ^ 4) - 1) = _
  rw [hK, iter_succ, l 0]
  show (getRel (run n 4 m (iter n 4 m (c 0) K ((c 0).map fun _ => 0)) (c 0) []) L == _) = _
  rw [h1]

def sTh (n m d1 d2 d3 : Nat) : Bool :=
  (List.range n).any fun v => (adj m d1 v && adj m d3 v) && adj m v d2
def sIn (n m d1 d2 d4 : Nat) : Bool :=
  (List.range n).any fun v => (adj m d1 v && adj m v d4) && sTh n m d1 d2 v
def sMid (n m d1 d2 d3 : Nat) : Bool :=
  (List.range n).any fun v => (adj m d1 v && adj m d3 v) && sIn n m d1 d2 v
def sOut (n m d1 d2 : Nat) : Bool :=
  (List.range n).any fun v => (adj m d1 v && adj m d2 v) && sMid n m d1 d2 v
def wheel (n m : Nat) : Bool :=
  (List.range n).any fun v1 => (List.range n).any fun v2 => adj m v1 v2 && sOut n m v1 v2

def cTh : Nat → List Rule :=
  cEx 4 (cAnd (cAnd (fun _ => [Rule.E 1 4]) (fun _ => [Rule.E 3 4])) (fun _ => [Rule.E 4 2]))
def cIn : Nat → List Rule := cEx 3 (cAnd (cAnd (fun _ => [Rule.E 1 3]) (fun _ => [Rule.E 3 4])) cTh)
def cMid : Nat → List Rule := cEx 4 (cAnd (cAnd (fun _ => [Rule.E 1 4]) (fun _ => [Rule.E 3 4])) cIn)
def cOut : Nat → List Rule := cEx 3 (cAnd (cAnd (fun _ => [Rule.E 1 3]) (fun _ => [Rule.E 2 3])) cMid)
def cPhi : Nat → List Rule := cNot (cEx 1 (cEx 2 (cAnd (fun _ => [Rule.E 1 2]) cOut)))

theorem good_th : Good cTh 6 (fun n m d1 d2 d3 _ => sTh n m d1 d2 d3) :=
  good_ex4 _ _ _ (good_and _ _ _ _ _ _ (good_and _ _ _ _ _ _ good_E14 good_E34) good_E42)

theorem good_in : Good cIn 11 (fun n m d1 d2 _ d4 => sIn n m d1 d2 d4) :=
  good_ex3 _ _ _ (good_and _ _ _ _ _ _ (good_and _ _ _ _ _ _ good_E13 good_E34) good_th)

theorem good_mid : Good cMid 16 (fun n m d1 d2 d3 _ => sMid n m d1 d2 d3) :=
  good_ex4 _ _ _ (good_and _ _ _ _ _ _ (good_and _ _ _ _ _ _ good_E14 good_E34) good_in)

theorem good_out : Good cOut 21 (fun n m d1 d2 _ _ => sOut n m d1 d2) :=
  good_ex3 _ _ _ (good_and _ _ _ _ _ _ (good_and _ _ _ _ _ _ good_E13 good_E23) good_mid)

theorem good_phi : Good cPhi 26 (fun n m _ _ _ _ => !wheel n m) :=
  good_not _ _ _ (good_ex1 _ _ _ (good_ex2 _ _ _ (good_and _ _ _ _ _ _ good_E12 good_out)))

def rules : List Rule :=
  [.E 1 2, .E 1 3, .E 2 3, .E 1 4, .E 3 4, .E 4 2, .and 4 5, .and 7 6, .ex 4 8, .and 2 5, .and 10 9, .ex 3 11, .and 7 12, .ex 4 13, .and 2 3, .and 15 14, .ex 3 16, .and 1 17, .ex 2 18, .ex 1 19, .not 20]

def s1 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun _ m d1 d2 _ _ => adj m d1 d2
def s2 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun _ m d1 _ d3 _ => adj m d1 d3
def s3 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun _ m _ d2 d3 _ => adj m d2 d3
def s4 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun _ m d1 _ _ d4 => adj m d1 d4
def s5 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun _ m _ _ d3 d4 => adj m d3 d4
def s6 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun _ m _ d2 _ d4 => adj m d4 d2
def s7 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 d3 d4 => s4 n m d1 d2 d3 d4 && s5 n m d1 d2 d3 d4
def s8 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 d3 d4 => s7 n m d1 d2 d3 d4 && s6 n m d1 d2 d3 d4
def s9 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 d3 _ => (List.range n).any fun v => s8 n m d1 d2 d3 v
def s10 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 d3 d4 => s2 n m d1 d2 d3 d4 && s5 n m d1 d2 d3 d4
def s11 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 d3 d4 => s10 n m d1 d2 d3 d4 && s9 n m d1 d2 d3 d4
def s12 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 _ d4 => (List.range n).any fun v => s11 n m d1 d2 v d4
def s13 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 d3 d4 => s7 n m d1 d2 d3 d4 && s12 n m d1 d2 d3 d4
def s14 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 d3 _ => (List.range n).any fun v => s13 n m d1 d2 d3 v
def s15 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 d3 d4 => s2 n m d1 d2 d3 d4 && s3 n m d1 d2 d3 d4
def s16 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 d3 d4 => s15 n m d1 d2 d3 d4 && s14 n m d1 d2 d3 d4
def s17 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 _ d4 => (List.range n).any fun v => s16 n m d1 d2 v d4
def s18 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 d3 d4 => s1 n m d1 d2 d3 d4 && s17 n m d1 d2 d3 d4
def s19 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 _ d3 d4 => (List.range n).any fun v => s18 n m d1 v d3 d4
def s20 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m _ d2 d3 d4 => (List.range n).any fun v => s19 n m v d2 d3 d4
def s21 : Nat → Nat → Nat → Nat → Nat → Nat → Bool := fun n m d1 d2 d3 d4 => !s20 n m d1 d2 d3 d4

theorem step (n m : Nat) (prv : List Nat) (rs : List Rule) (rl : Rule) (vals : List Nat) (v : Nat)
    (h : run n 4 m prv rs [] = vals) (hv : evalRule n 4 m prv vals rl = v) :
    run n 4 m prv (rs ++ [rl]) [] = vals ++ [v] := by
  rw [run_append, h, run_one, hv]

theorem runK (n m : Nat) (hn : 0 < n) (prv : List Nat) :
    getRel (run n 4 m prv rules []) 21 = mk4 n (s21 n m) := by
  have h0 : run n 4 m prv [] [] = [] := rfl
  have h1 : run n 4 m prv [Rule.E 1 2] [] =
      [mk4 n (s1 n m)] :=
    step n m prv [] (Rule.E 1 2) [] (mk4 n (s1 n m)) h0 rfl
  have h2 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m)] :=
    step n m prv [Rule.E 1 2] (Rule.E 1 3) [mk4 n (s1 n m)] (mk4 n (s2 n m)) h1 rfl
  have h3 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3] (Rule.E 2 3) [mk4 n (s1 n m), mk4 n (s2 n m)] (mk4 n (s3 n m)) h2 rfl
  have h4 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3] (Rule.E 1 4) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m)] (mk4 n (s4 n m)) h3 rfl
  have h5 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4] (Rule.E 3 4) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m)] (mk4 n (s5 n m)) h4 rfl
  have h6 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4] (Rule.E 4 2) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m)] (mk4 n (s6 n m)) h5 rfl
  have h7 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2] (Rule.and 4 5) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m)] (mk4 n (s7 n m)) h6 (maskOf_and (n ^ 4) (fun t => s4 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)) (fun t => s5 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)))
  have h8 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5] (Rule.and 7 6) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m)] (mk4 n (s8 n m)) h7 (maskOf_and (n ^ 4) (fun t => s7 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)) (fun t => s6 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)))
  have h9 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6] (Rule.ex 4 8) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m)] (mk4 n (s9 n m)) h8 (mk4_ex4 n hn (s8 n m))
  have h10 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8] (Rule.and 2 5) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m)] (mk4 n (s10 n m)) h9 (maskOf_and (n ^ 4) (fun t => s2 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)) (fun t => s5 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)))
  have h11 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5] (Rule.and 10 9) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m)] (mk4 n (s11 n m)) h10 (maskOf_and (n ^ 4) (fun t => s10 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)) (fun t => s9 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)))
  have h12 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9] (Rule.ex 3 11) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m)] (mk4 n (s12 n m)) h11 (mk4_ex3 n hn (s11 n m))
  have h13 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11] (Rule.and 7 12) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m)] (mk4 n (s13 n m)) h12 (maskOf_and (n ^ 4) (fun t => s7 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)) (fun t => s12 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)))
  have h14 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12] (Rule.ex 4 13) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m)] (mk4 n (s14 n m)) h13 (mk4_ex4 n hn (s13 n m))
  have h15 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13] (Rule.and 2 3) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m)] (mk4 n (s15 n m)) h14 (maskOf_and (n ^ 4) (fun t => s2 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)) (fun t => s3 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)))
  have h16 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m), mk4 n (s16 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3] (Rule.and 15 14) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m)] (mk4 n (s16 n m)) h15 (maskOf_and (n ^ 4) (fun t => s15 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)) (fun t => s14 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)))
  have h17 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14, Rule.ex 3 16] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m), mk4 n (s16 n m), mk4 n (s17 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14] (Rule.ex 3 16) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m), mk4 n (s16 n m)] (mk4 n (s17 n m)) h16 (mk4_ex3 n hn (s16 n m))
  have h18 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14, Rule.ex 3 16, Rule.and 1 17] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m), mk4 n (s16 n m), mk4 n (s17 n m), mk4 n (s18 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14, Rule.ex 3 16] (Rule.and 1 17) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m), mk4 n (s16 n m), mk4 n (s17 n m)] (mk4 n (s18 n m)) h17 (maskOf_and (n ^ 4) (fun t => s1 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)) (fun t => s17 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)))
  have h19 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14, Rule.ex 3 16, Rule.and 1 17, Rule.ex 2 18] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m), mk4 n (s16 n m), mk4 n (s17 n m), mk4 n (s18 n m), mk4 n (s19 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14, Rule.ex 3 16, Rule.and 1 17] (Rule.ex 2 18) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m), mk4 n (s16 n m), mk4 n (s17 n m), mk4 n (s18 n m)] (mk4 n (s19 n m)) h18 (mk4_ex2 n hn (s18 n m))
  have h20 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14, Rule.ex 3 16, Rule.and 1 17, Rule.ex 2 18, Rule.ex 1 19] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m), mk4 n (s16 n m), mk4 n (s17 n m), mk4 n (s18 n m), mk4 n (s19 n m), mk4 n (s20 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14, Rule.ex 3 16, Rule.and 1 17, Rule.ex 2 18] (Rule.ex 1 19) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m), mk4 n (s16 n m), mk4 n (s17 n m), mk4 n (s18 n m), mk4 n (s19 n m)] (mk4 n (s20 n m)) h19 (mk4_ex1 n hn (s19 n m))
  have h21 : run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14, Rule.ex 3 16, Rule.and 1 17, Rule.ex 2 18, Rule.ex 1 19, Rule.not 20] [] =
      [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m), mk4 n (s16 n m), mk4 n (s17 n m), mk4 n (s18 n m), mk4 n (s19 n m), mk4 n (s20 n m), mk4 n (s21 n m)] :=
    step n m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14, Rule.ex 3 16, Rule.and 1 17, Rule.ex 2 18, Rule.ex 1 19] (Rule.not 20) [mk4 n (s1 n m), mk4 n (s2 n m), mk4 n (s3 n m), mk4 n (s4 n m), mk4 n (s5 n m), mk4 n (s6 n m), mk4 n (s7 n m), mk4 n (s8 n m), mk4 n (s9 n m), mk4 n (s10 n m), mk4 n (s11 n m), mk4 n (s12 n m), mk4 n (s13 n m), mk4 n (s14 n m), mk4 n (s15 n m), mk4 n (s16 n m), mk4 n (s17 n m), mk4 n (s18 n m), mk4 n (s19 n m), mk4 n (s20 n m)] (mk4 n (s21 n m)) h20 (maskOf_not (n ^ 4) (fun t => s20 n m (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4)))
  show getRel (run n 4 m prv [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 1 4, Rule.E 3 4, Rule.E 4 2, Rule.and 4 5, Rule.and 7 6, Rule.ex 4 8, Rule.and 2 5, Rule.and 10 9, Rule.ex 3 11, Rule.and 7 12, Rule.ex 4 13, Rule.and 2 3, Rule.and 15 14, Rule.ex 3 16, Rule.and 1 17, Rule.ex 2 18, Rule.ex 1 19, Rule.not 20] []) 21 = _
  rw [h21]
  rfl

theorem answer_eq (n m : Nat) (hn : 0 < n) : answer n 4 m rules = !wheel n m := by
  have hpos : 0 < rules.length * n ^ 4 := Nat.mul_pos (by decide) (Nat.pow_pos hn)
  obtain ⟨K, hK⟩ : ∃ K, rules.length * n ^ 4 = K + 1 := ⟨rules.length * n ^ 4 - 1, by omega⟩
  show (getRel (iter n 4 m rules (rules.length * n ^ 4) (rules.map fun _ => 0)) rules.length ==
    2 ^ (n ^ 4) - 1) = _
  rw [hK, iter_succ]
  show (getRel (run n 4 m (iter n 4 m rules K (rules.map fun _ => 0)) rules []) 21 == _) = _
  rw [runK n m hn]
  exact mk4_const n hn (!wheel n m)

theorem rules_len : rules.length = 21 := by decide

theorem rules_wf : WellFormed 4 false rules = true := by decide

theorem threeCol_iff (n m : Nat) : threeCol n m = true ↔ ∃ c, c < 3 ^ n ∧
    ∀ u, u < n → ∀ v, v < n → (adj m u v && (dig 3 c (u + 1) == dig 3 c (v + 1))) = false := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']

theorem wheel_sound (n m : Nat) (h : wheel n m = true) : threeCol n m = false := by
  rw [Bool.eq_false_iff]
  intro hc
  rw [threeCol_iff] at hc
  obtain ⟨c, _, hc⟩ := hc
  simp only [wheel, sOut, sMid, sIn, sTh, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨v1, h1, v2, h2, e12, v3, h3, ⟨e13, e23⟩, v4, h4, ⟨e14, e34⟩, v5, h5, ⟨e15, e54⟩, v6, h6,
    ⟨e16, e56⟩, e62⟩ := h
  have ne : ∀ u v, u < n → v < n → adj m u v = true → dig 3 c (u + 1) ≠ dig 3 c (v + 1) := by
    intro u v hu hv ha heq
    have h0 := hc u hu v hv
    rw [ha, heq] at h0
    simp at h0
  have b : ∀ u, dig 3 c (u + 1) < 3 := fun u => dig_lt 3 c _ (by omega)
  have n12 := ne v1 v2 h1 h2 e12
  have n13 := ne v1 v3 h1 h3 e13
  have n23 := ne v2 v3 h2 h3 e23
  have n14 := ne v1 v4 h1 h4 e14
  have n34 := ne v3 v4 h3 h4 e34
  have n15 := ne v1 v5 h1 h5 e15
  have n54 := ne v5 v4 h5 h4 e54
  have n16 := ne v1 v6 h1 h6 e16
  have n56 := ne v5 v6 h5 h6 e56
  have n62 := ne v6 v2 h6 h2 e62
  have b1 := b v1
  have b2 := b v2
  have b3 := b v3
  have b4 := b v4
  have b5 := b v5
  have b6 := b v6
  omega

def proper (n m c : Nat) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v => !(adj m u v && dig 3 c (u + 1) == dig 3 c (v + 1))

theorem proper_col (n m c : Nat) (hc : c < 3 ^ n) (h : proper n m c = true) : threeCol n m = true := by
  unfold threeCol
  rw [List.any_eq_true]
  exact ⟨c, List.mem_range.mpr hc, h⟩

def properLt (n m c : Nat) : Bool :=
  (List.range n).all fun v => (List.range v).all fun u =>
    !(Nat.testBit m (v * (v - 1) / 2 + u) && dig 3 c (u + 1) == dig 3 c (v + 1))

theorem adj_self (m u : Nat) : adj m u u = false := by
  unfold adj
  simp

theorem adj_lt (m u v : Nat) (h : u < v) : adj m u v = Nat.testBit m (v * (v - 1) / 2 + u) := by
  unfold adj pairIdx
  have h1 : min u v = u := Nat.min_eq_left (Nat.le_of_lt h)
  have h2 : max u v = v := Nat.max_eq_right (Nat.le_of_lt h)
  have h3 : (u != v) = true := by simp [Nat.ne_of_lt h]
  simp only [h1, h2, h3, Bool.true_and]

theorem adj_gt (m u v : Nat) (h : u < v) : adj m v u = Nat.testBit m (v * (v - 1) / 2 + u) := by
  unfold adj pairIdx
  have h1 : min v u = u := Nat.min_eq_right (Nat.le_of_lt h)
  have h2 : max v u = v := Nat.max_eq_left (Nat.le_of_lt h)
  have h3 : (v != u) = true := by simp [Nat.ne_of_gt h]
  simp only [h1, h2, h3, Bool.true_and]

theorem properLt_proper (n m c : Nat) (h : properLt n m c = true) : proper n m c = true := by
  unfold proper
  unfold properLt at h
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h ⊢
  intro u hu v hv
  rcases Nat.lt_trichotomy u v with huv | huv | huv
  · rw [adj_lt m u v huv]
    exact h v hv u huv
  · subst huv
    rw [adj_self]
    rfl
  · have e : (dig 3 c (u + 1) == dig 3 c (v + 1)) = (dig 3 c (v + 1) == dig 3 c (u + 1)) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact eq_comm
    rw [adj_gt m v u huv, e]
    exact h u hu v huv

def wheelAt (n m v1 v2 v3 v4 v5 v6 : Nat) : Bool :=
  decide (v1 < n) && decide (v2 < n) && decide (v3 < n) && decide (v4 < n) && decide (v5 < n) &&
    decide (v6 < n) && adj m v1 v2 && adj m v1 v3 && adj m v2 v3 && adj m v1 v4 && adj m v3 v4 &&
    adj m v1 v5 && adj m v5 v4 && adj m v1 v6 && adj m v5 v6 && adj m v6 v2

theorem wheelAt_wheel (n m v1 v2 v3 v4 v5 v6 : Nat) (h : wheelAt n m v1 v2 v3 v4 v5 v6 = true) :
    wheel n m = true := by
  simp only [wheelAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, e12⟩, e13⟩, e23⟩, e14⟩, e34⟩, e15⟩, e54⟩, e16⟩, e56⟩, e62⟩ := h
  simp only [wheel, sOut, sMid, sIn, sTh, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨v1, h1, v2, h2, e12, v3, h3, ⟨e13, e23⟩, v4, h4, ⟨e14, e34⟩, v5, h5, ⟨e15, e54⟩, v6, h6,
    ⟨e16, e56⟩, e62⟩

def check (n m x : Nat) : Bool :=
  if x < 729 then decide (x < 3 ^ n) && properLt n m x
  else wheelAt n m (dig 6 (x - 729) 1) (dig 6 (x - 729) 2) (dig 6 (x - 729) 3) (dig 6 (x - 729) 4)
    (dig 6 (x - 729) 5) (dig 6 (x - 729) 6)

theorem check_right (n m x : Nat) (hn : 0 < n) (h : check n m x = true) :
    answer n 4 m rules = threeCol n m := by
  rw [answer_eq n m hn]
  unfold check at h
  by_cases hx : x < 729
  · simp only [hx, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc := proper_col n m x h.1 (properLt_proper n m x h.2)
    have hw : wheel n m = false := by
      rw [Bool.eq_false_iff]
      intro hw
      have h0 := wheel_sound n m hw
      rw [hc] at h0
      exact Bool.noConfusion h0
    rw [hw, hc]
    rfl
  · simp only [hx, ↓reduceIte] at h
    have hw := wheelAt_wheel _ _ _ _ _ _ _ _ h
    rw [hw, wheel_sound n m hw]
    rfl

def checkFrom (n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | m, x :: xs => check n m x && checkFrom n (m + 1) xs

theorem checkFrom_right (n : Nat) (hn : 0 < n) : ∀ (xs : List Nat) (m0 : Nat), checkFrom n m0 xs = true →
    ∀ i, i < xs.length → answer n 4 (m0 + i) rules = threeCol n (m0 + i) := by
  intro xs
  induction xs with
  | nil =>
    intro m0 _ i hi
    simp at hi
  | cons x xs ih =>
    intro m0 h i hi
    simp only [checkFrom, Bool.and_eq_true] at h
    cases i with
    | zero => exact check_right n m0 x hn h.1
    | succ j =>
      have h0 := ih (m0 + 1) h.2 j (by simpa using hi)
      have e : m0 + (j + 1) = m0 + 1 + j := by omega
      rw [e]
      exact h0

theorem cf_right (n : Nat) (hn : 0 < n) (xs : List Nat) (m0 : Nat) (h : checkFrom n m0 xs = true) (m : Nat)
    (h1 : m0 ≤ m) (h2 : m < m0 + xs.length) : answer n 4 m rules = threeCol n m := by
  have h0 := checkFrom_right n hn xs m0 h (m - m0) (by omega)
  have e : m0 + (m - m0) = m := by omega
  rw [e] at h0
  exact h0

def t1_0 : List Nat :=
  [0]

theorem t1_0_len : t1_0.length = 1 := by decide +kernel

theorem t1_0_ok : checkFrom 1 0 t1_0 = true := by decide +kernel

theorem all1 (m : Nat) (hm : m < 1) : answer 1 4 m rules = threeCol 1 m := by
  exact cf_right 1 (by omega) t1_0 0 t1_0_ok m (by omega) (by rw [t1_0_len]; omega)

def t2_0 : List Nat :=
  [0,3]

theorem t2_0_len : t2_0.length = 2 := by decide +kernel

theorem t2_0_ok : checkFrom 2 0 t2_0 = true := by decide +kernel

theorem all2 (m : Nat) (hm : m < 2) : answer 2 4 m rules = threeCol 2 m := by
  exact cf_right 2 (by omega) t2_0 0 t2_0_ok m (by omega) (by rw [t2_0_len]; omega)

def t3_0 : List Nat :=
  [0,3,9,12,9,3,9,21]

theorem t3_0_len : t3_0.length = 8 := by decide +kernel

theorem t3_0_ok : checkFrom 3 0 t3_0 = true := by decide +kernel

theorem all3 (m : Nat) (hm : m < 8) : answer 3 4 m rules = threeCol 3 m := by
  exact cf_right 3 (by omega) t3_0 0 t3_0_ok m (by omega) (by rw [t3_0_len]; omega)

def t4_0 : List Nat :=
  [0,3,9,12,9,3,9,21,27,30,36,39,36,30,36,48,27,3,36,12,36,3,36,21,27,57,36,66,36,57,36,75,27,30,9,12,9,30,9,21,27,30,63,66,63,30,63,48,27,57,63,12,63,57,63,21,27,57,63,66,63,57,63,26943]

theorem t4_0_len : t4_0.length = 64 := by decide +kernel

theorem t4_0_ok : checkFrom 4 0 t4_0 = true := by decide +kernel

theorem all4 (m : Nat) (hm : m < 64) : answer 4 4 m rules = threeCol 4 m := by
  exact cf_right 4 (by omega) t4_0 0 t4_0_ok m (by omega) (by rw [t4_0_len]; omega)

def t5_0 : List Nat :=
  [0,3,9,12,9,3,9,21,27,30,36,39,36,30,36,48,27,3,36,12,36,3,36,21,27,57,36,66,36,57,36,75,27,30,9,12,9,30,9,21,27,30,63,66,63,30,63,48,27,57,63,12,63,57,63,21,27,57,63,66,63,57,63,26943,81,84,90,93,90,84,90,102,108,111,117,120,117,111,117,129,108,84,117,93,117,84,117,102,108,138,117,147,117,138,117,156,108,111,90,93,90,111,90,102,108,111,144,147,144,111,144,129,108,138,144,93,144,138,144,102,108,138,144,147,144,138,144,26943,81,3,90,12,90,3,90,21,108,30,117,39,117,30,117,48,108,3,117,12,117,3,117,21,108,57,117,66,117,57,117,75,108,30,90,12,90,30,90,21,108,30,144,66,144,30,144,48,108,57,144,12,144,57,144,21,108,57,144,66,144,57,144,26943,81,165,90,174,90,165,90,183,108,192,117,201,117,192,117,210,108,165,117,174,117,165,117,183,108,219,117,228,117,219,117,237,108,192,90,174,90,192,90,183,108,192,144,228,144,192,144,210,108,219,144,174,144,219,144,183,108,219,144,228,144,219,144,26943,81,84,9,12,9,84,9,21,108,111,36,39,36,111,36,48,108,84,36,12,36,84,36,21,108,138,36,66,36,138,36,75,108,111,9,12,9,111,9,21,108,111,63,66,63,111,63,48,108,138,63,12,63,138,63,21,108,138,63,66,63,138,63,26943,81,84,171,174,171,84,171,102,108,111,198,201,198,111,198,129,108,84,198,174,198,84,198,102,108,138,198,228,198,138,198,156,108,111,171,174,171,111,171,102,108,111,225,228,225,111,225,129,108,138,225,174,225,138,225,102,108,138,225,228,225,138,225,26943,81,165,171,12,171,165,171,21,108,192,198,39,198,192,198,48,108,165,198,12,198,165,198,21,108,219,198,66,198,219,198,75,108,192,171,12,171,192,171,21,108,192,225,66,225,192,225,48,108,219,225,12,225,219,225,21,108,219,225,66,225,219,225,26943,81,165,171,174,171,165,171,34719,108,192,198,201,198,192,198,34719,108,165,198,174,198,165,198,34719,108,219,198,228,198,219,198,34719,108,192,171,174,171,192,171,34719,108,192,225,228,225,192,225,34719,108,219,225,174,225,219,225,34719,108,219,225,228,225,219,225,26943,81,84,90,93,90,84,90,102,27,30,36,39,36,30,36,48,27,84,36,93,36,84,36,102,27,57,36,66,36,57,36,75,27,30,90,93,90,30,90,102,27,30,63,66,63,30,63,48,27,57,63,93,63,57,63,102,27,57,63,66,63,57,63,26943,81,84,90,93,90,84,90,102,189,192,198,201,198,192,198,210,189,84,198,93,198,84,198,102,189,138,198,147,198,138,198,156,189,192,90,93,90,192,90,102,189,192,144,147,144,192,144,210,189,138,144,93,144,138,144,102,189,138,144,147,144,138,144,26943,81,165,90,174,90,165,90,183,189,30,198,39,198,30,198,48,189,165,198,174,198,165,198,183,189,57,198,66,198,57,198,75,189,30,90,174,90,30,90,183,189,30,144,66,144,30,144,48,189,57,144,174,144,57,144,183,189,57,144,66,144,57,144,26943,81,165,90,174,90,165,90,183,189,192,198,201,198,192,198,210,189,165,198,174,198,165,198,183,189,36051,198,36051,198,36051,198,36015,189,192,90,174,90,192,90,183,189,192,144,210,144,192,144,210,189,174,144,174,144,183,144,183,189,36051,144,36051,144,36051,144,26943,81,84,171,174,171,84,171,102,189,192,36,39,36,192,36,48,189,84,36,174,36,84,36,102,189,138,36,66,36,138,36,75,189,192,171,174,171,192,171,102,189,192,63,66,63,192,63,48,189,138,63,174,63,138,63,102,189,138,63,66,63,138,63,26943,81,84,171,174,171,84,171,102,189,192,198,201,198,192,198,156,189,84,198,174,198,84,198,102,189,138,198,156,198,138,198,156,189,192,171,174,171,192,171,102,189,192,36273,36273,192,192,36273,22191,189,138,174,174,138,138,102,102,189,138,36273,29787,138,138,36273,26943,81,165,171,174,171,165,171,48,189,192,198,39,198,192,198,48,189,165,198,174,198,165,198,75,189,66,198,66,198,75,198,75,189,192,171,174,171,192,171,48,189,192,66,66,192,192,48,48,189,174,174,174,36274,36274,36274,22186,189,66,66,66,36274,29782,36274,26943,81,165,171,174,171,165,171,34719,189,192,198,201,198,192,198,34719,189,165,198,174,198,165,198,34719,189,36051,198,36051,198,36051,198,34719,189,192,171,174,171,192,171,34719,189,192,36273,36303,192,192,36273,34719,189,174,174,174,36274,36298,36274,34719,189,36051,36273,36051,36274,36051,36273,26943]

theorem t5_0_len : t5_0.length = 1024 := by decide +kernel

theorem t5_0_ok : checkFrom 5 0 t5_0 = true := by decide +kernel

theorem all5 (m : Nat) (hm : m < 1024) : answer 5 4 m rules = threeCol 5 m := by
  exact cf_right 5 (by omega) t5_0 0 t5_0_ok m (by omega) (by rw [t5_0_len]; omega)

def t6_0 : List Nat :=
  [0,3,9,12,9,3,9,21,27,30,36,39,36,30,36,48,27,3,36,12,36,3,36,21,27,57,36,66,36,57,36,75,27,30,9,12,9,30,9,21,27,30,63,66,63,30,63,48,27,57,63,12,63,57,63,21,27,57,63,66,63,57,63,26943,81,84,90,93,90,84,90,102,108,111,117,120,117,111,117,129,108,84,117,93,117,84,117,102,108,138,117,147,117,138,117,156,108,111,90,93,90,111,90,102,108,111,144,147,144,111,144,129,108,138,144,93,144,138,144,102,108,138,144,147,144,138,144,26943,81,3,90,12,90,3,90,21,108,30,117,39,117,30,117,48,108,3,117,12,117,3,117,21,108,57,117,66,117,57,117,75,108,30,90,12,90,30,90,21,108,30,144,66,144,30,144,48,108,57,144,12,144,57,144,21,108,57,144,66,144,57,144,26943,81,165,90,174,90,165,90,183,108,192,117,201,117,192,117,210,108,165,117,174,117,165,117,183,108,219,117,228,117,219,117,237,108,192,90,174,90,192,90,183,108,192,144,228,144,192,144,210,108,219,144,174,144,219,144,183,108,219,144,228,144,219,144,26943,81,84,9,12,9,84,9,21,108,111,36,39,36,111,36,48,108,84,36,12,36,84,36,21,108,138,36,66,36,138,36,75,108,111,9,12,9,111,9,21,108,111,63,66,63,111,63,48,108,138,63,12,63,138,63,21,108,138,63,66,63,138,63,26943,81,84,171,174,171,84,171,102,108,111,198,201,198,111,198,129,108,84,198,174,198,84,198,102,108,138,198,228,198,138,198,156,108,111,171,174,171,111,171,102,108,111,225,228,225,111,225,129,108,138,225,174,225,138,225,102,108,138,225,228,225,138,225,26943,81,165,171,12,171,165,171,21,108,192,198,39,198,192,198,48,108,165,198,12,198,165,198,21,108,219,198,66,198,219,198,75,108,192,171,12,171,192,171,21,108,192,225,66,225,192,225,48,108,219,225,12,225,219,225,21,108,219,225,66,225,219,225,26943,81,165,171,174,171,165,171,34719,108,192,198,201,198,192,198,34719,108,165,198,174,198,165,198,34719,108,219,198,228,198,219,198,34719,108,192,171,174,171,192,171,34719,108,192,225,228,225,192,225,34719,108,219,225,174,225,219,225,34719,108,219,225,228,225,219,225,26943,81,84,90,93,90,84,90,102,27,30,36,39,36,30,36,48,27,84,36,93,36,84,36,102,27,57,36,66,36,57,36,75,27,30,90,93,90,30,90,102,27,30,63,66,63,30,63,48,27,57,63,93,63,57,63,102,27,57,63,66,63,57,63,26943,81,84,90,93,90,84,90,102,189,192,198,201,198,192,198,210,189,84,198,93,198,84,198,102,189,138,198,147,198,138,198,156,189,192,90,93,90,192,90,102,189,192,144,147,144,192,144,210,189,138,144,93,144,138,144,102,189,138,144,147,144,138,144,26943,81,165,90,174,90,165,90,183,189,30,198,39,198,30,198,48,189,165,198,174,198,165,198,183,189,57,198,66,198,57,198,75,189,30,90,174,90,30,90,183,189,30,144,66,144,30,144,48,189,57,144,174,144,57,144,183,189,57,144,66,144,57,144,26943,81,165,90,174,90,165,90,183,189,192,198,201,198,192,198,210,189,165,198,174,198,165,198,183,189,36051,198,36051,198,36051,198,36015,189,192,90,174,90,192,90,183,189,192,144,210,144,192,144,210,189,174,144,174,144,183,144,183,189,36051,144,36051,144,36051,144,26943,81,84,171,174,171,84,171,102,189,192,36,39,36,192,36,48,189,84,36,174,36,84,36,102,189,138,36,66,36,138,36,75,189,192,171,174,171,192,171,102,189,192,63,66,63,192,63,48,189,138,63,174,63,138,63,102,189,138,63,66,63,138,63,26943,81,84,171,174,171,84,171,102,189,192,198,201,198,192,198,156,189,84,198,174,198,84,198,102,189,138,198,156,198,138,198,156,189,192,171,174,171,192,171,102,189,192,36273,36273,192,192,36273,22191,189,138,174,174,138,138,102,102,189,138,36273,29787,138,138,36273,26943,81,165,171,174,171,165,171,48,189,192,198,39,198,192,198,48,189,165,198,174,198,165,198,75,189,66,198,66,198,75,198,75,189,192,171,174,171,192,171,48,189,192,66,66,192,192,48,48,189,174,174,174,36274,36274,36274,22186,189,66,66,66,36274,29782,36274,26943,81,165,171,174,171,165,171,34719,189,192,198,201,198,192,198,34719,189,165,198,174,198,165,198,34719,189,36051,198,36051,198,36051,198,34719,189,192,171,174,171,192,171,34719,189,192,36273,36303,192,192,36273,34719,189,174,174,174,36274,36298,36274,34719,189,36051,36273,36051,36274,36051,36273,26943,243,246,252,255,252,246,252,264,270,273,279,282,279,273,279,291,270,246,279,255,279,246,279,264,270,300,279,309,279,300,279,318,270,273,252,255,252,273,252,264,270,273,306,309,306,273,306,291,270,300,306,255,306,300,306,264,270,300,306,309,306,300,306,26943,324,327,333,336,333,327,333,345,351,354,360,363,360,354,360,372,351,327,360,336,360,327,360,345,351,381,360,390,360,381,360,399,351,354,333,336,333,354,333,345,351,354,387,390,387,354,387,372,351,381,387,336,387,381,387,345,351,381,387,390,387,381,387,26943,324,246,333,255,333,246,333,264,351,273,360,282,360,273,360,291,351,246,360,255,360,246,360,264,351,300,360,309,360,300,360,318,351,273,333,255,333,273,333,264,351,273,387,309,387,273,387,291,351,300,387,255,387,300,387,264,351,300,387,309,387,300,387,26943,324,408,333,417,333,408,333,426,351,435,360,444,360,435,360,453,351,408,360,417,360,408,360,426,351,462,360,471,360,462,360,480,351,435,333,417,333,435,333,426,351,435,387,471,387,435,387,453,351,462,387,417,387,462,387,426,351,462,387,471,387,462,387,26943,324,327,252,255,252,327,252,264,351,354,279,282,279,354,279,291,351,327,279,255,279,327,279,264,351,381,279,309,279,381,279,318,351,354,252,255,252,354,252,264,351,354,306,309,306,354,306,291,351,381,306,255,306,381,306,264,351,381,306,309,306,381,306,26943,324,327,414,417,414,327,414,345,351,354,441,444,441,354,441,372,351,327,441,417,441,327,441,345,351,381,441,471,441,381,441,399,351,354,414,417,414,354,414,345,351,354,468,471,468,354,468,372,351,381,468,417,468,381,468,345,351,381,468,471,468,381,468,26943,324,408,414,255,414,408,414,264,351,435,441,282,441,435,441,291,351,408,441,255,441,408,441,264,351,462,441,309,441,462,441,318,351,435,414,255,414,435,414,264,351,435,468,309,468,435,468,291,351,462,468,255,468,462,468,264,351,462,468,309,468,462,468,26943,324,408,414,417,414,408,414,34719,351,435,441,444,441,435,441,34719,351,408,441,417,441,408,441,34719,351,462,441,471,441,462,441,34719,351,435,414,417,414,435,414,34719,351,435,468,471,468,435,468,34719,351,462,468,417,468,462,468,34719,351,462,468,471,468,462,468,26943,324,327,333,336,333,327,333,345,270,273,279,282,279,273,279,291,270,327,279,336,279,327,279,345,270,300,279,309,279,300,279,318,270,273,333,336,333,273,333,345,270,273,306,309,306,273,306,291,270,300,306,336,306,300,306,345,270,300,306,309,306,300,306,26943,324,327,333,336,333,327,333,345,432,435,441,444,441,435,441,453,432,327,441,336,441,327,441,345,432,381,441,390,441,381,441,399,432,435,333,336,333,435,333,345,432,435,387,390,387,435,387,453,432,381,387,336,387,381,387,345,432,381,387,390,387,381,387,26943,324,408,333,417,333,408,333,426,432,273,441,282,441,273,441,291,432,408,441,417,441,408,441,426,432,300,441,309,441,300,441,318,432,273,333,417,333,273,333,426,432,273,387,309,387,273,387,291,432,300,387,417,387,300,387,426,432,300,387,309,387,300,387,26943,324,408,333,417,333,408,333,426,432,435,441,444,441,435,441,453,432,408,441,417,441,408,441,426,432,36051,441,36051,441,36051,441,36015,432,435,333,417,333,435,333,426,432,435,387,453,387,435,387,453,432,417,387,417,387,426,387,426,432,36051,387,36051,387,36051,387,26943,324,327,414,417,414,327,414,345,432,435,279,282,279,435,279,291,432,327,279,417,279,327,279,345,432,381,279,309,279,381,279,318,432,435,414,417,414,435,414,345,432,435,306,309,306,435,306,291,432,381,306,417,306,381,306,345,432,381,306,309,306,381,306,26943,324,327,414,417,414,327,414,345,432,435,441,444,441,435,441,399,432,327,441,417,441,327,441,345,432,381,441,399,441,381,441,399,432,435,414,417,414,435,414,345,432,435,36273,36273,435,435,36273,22191,432,381,417,417,381,381,345,345,432,381,36273,29787,381,381,36273,26943,324,408,414,417,414,408,414,291,432,435,441,282,441,435,441,291,432,408,441,417,441,408,441,318,432,309,441,309,441,318,441,318,432,435,414,417,414,435,414,291,432,435,309,309,435,435,291,291,432,417,417,417,36274,36274,36274,22186,432,309,309,309,36274,29782,36274,26943,324,408,414,417,414,408,414,34719,432,435,441,444,441,435,441,34719,432,408,441,417,441,408,441,34719,432,36051,441,36051,441,36051,441,34719,432,435,414,417,414,435,414,34719,432,435,36273,36303,435,435,36273,34719,432,417,417,417,36274,36298,36274,34719,432,36051,36273,36051,36274,36051,36273,26943]

theorem t6_0_len : t6_0.length = 2048 := by decide +kernel

theorem t6_0_ok : checkFrom 6 0 t6_0 = true := by decide +kernel

def t6_1 : List Nat :=
  [243,3,252,12,252,3,252,21,270,30,279,39,279,30,279,48,270,3,279,12,279,3,279,21,270,57,279,66,279,57,279,75,270,30,252,12,252,30,252,21,270,30,306,66,306,30,306,48,270,57,306,12,306,57,306,21,270,57,306,66,306,57,306,26943,324,84,333,93,333,84,333,102,351,111,360,120,360,111,360,129,351,84,360,93,360,84,360,102,351,138,360,147,360,138,360,156,351,111,333,93,333,111,333,102,351,111,387,147,387,111,387,129,351,138,387,93,387,138,387,102,351,138,387,147,387,138,387,26943,324,3,333,12,333,3,333,21,351,30,360,39,360,30,360,48,351,3,360,12,360,3,360,21,351,57,360,66,360,57,360,75,351,30,333,12,333,30,333,21,351,30,387,66,387,30,387,48,351,57,387,12,387,57,387,21,351,57,387,66,387,57,387,26943,324,165,333,174,333,165,333,183,351,192,360,201,360,192,360,210,351,165,360,174,360,165,360,183,351,219,360,228,360,219,360,237,351,192,333,174,333,192,333,183,351,192,387,228,387,192,387,210,351,219,387,174,387,219,387,183,351,219,387,228,387,219,387,26943,324,84,252,12,252,84,252,21,351,111,279,39,279,111,279,48,351,84,279,12,279,84,279,21,351,138,279,66,279,138,279,75,351,111,252,12,252,111,252,21,351,111,306,66,306,111,306,48,351,138,306,12,306,138,306,21,351,138,306,66,306,138,306,26943,324,84,414,174,414,84,414,102,351,111,441,201,441,111,441,129,351,84,441,174,441,84,441,102,351,138,441,228,441,138,441,156,351,111,414,174,414,111,414,102,351,111,468,228,468,111,468,129,351,138,468,174,468,138,468,102,351,138,468,228,468,138,468,26943,324,165,414,12,414,165,414,21,351,192,441,39,441,192,441,48,351,165,441,12,441,165,441,21,351,219,441,66,441,219,441,75,351,192,414,12,414,192,414,21,351,192,468,66,468,192,468,48,351,219,468,12,468,219,468,21,351,219,468,66,468,219,468,26943,324,165,414,174,414,165,414,34719,351,192,441,201,441,192,441,34719,351,165,441,174,441,165,441,34719,351,219,441,228,441,219,441,34719,351,192,414,174,414,192,414,34719,351,192,468,228,468,192,468,34719,351,219,468,174,468,219,468,34719,351,219,468,228,468,219,468,26943,324,84,333,93,333,84,333,102,270,30,279,39,279,30,279,48,270,84,279,93,279,84,279,102,270,57,279,66,279,57,279,75,270,30,333,93,333,30,333,102,270,30,306,66,306,30,306,48,270,57,306,93,306,57,306,102,270,57,306,66,306,57,306,26943,324,84,333,93,333,84,333,102,432,192,441,201,441,192,441,210,432,84,441,93,441,84,441,102,432,138,441,147,441,138,441,156,432,192,333,93,333,192,333,102,432,192,387,147,387,192,387,210,432,138,387,93,387,138,387,102,432,138,387,147,387,138,387,26943,324,165,333,174,333,165,333,183,432,30,441,39,441,30,441,48,432,165,441,174,441,165,441,183,432,57,441,66,441,57,441,75,432,30,333,174,333,30,333,183,432,30,387,66,387,30,387,48,432,57,387,174,387,57,387,183,432,57,387,66,387,57,387,26943,324,165,333,174,333,165,333,183,432,192,441,201,441,192,441,210,432,165,441,174,441,165,441,183,432,36051,441,36051,441,36051,441,36015,432,192,333,174,333,192,333,183,432,192,387,210,387,192,387,210,432,174,387,174,387,183,387,183,432,36051,387,36051,387,36051,387,26943,324,84,414,174,414,84,414,102,432,192,279,39,279,192,279,48,432,84,279,174,279,84,279,102,432,138,279,66,279,138,279,75,432,192,414,174,414,192,414,102,432,192,306,66,306,192,306,48,432,138,306,174,306,138,306,102,432,138,306,66,306,138,306,26943,324,84,414,174,414,84,414,102,432,192,441,201,441,192,441,156,432,84,441,174,441,84,441,102,432,138,441,156,441,138,441,156,432,192,414,174,414,192,414,102,432,192,36273,36273,192,192,36273,22191,432,138,174,174,138,138,102,102,432,138,36273,29787,138,138,36273,26943,324,165,414,174,414,165,414,48,432,192,441,39,441,192,441,48,432,165,441,174,441,165,441,75,432,66,441,66,441,75,441,75,432,192,414,174,414,192,414,48,432,192,66,66,192,192,48,48,432,174,174,174,36274,36274,36274,22186,432,66,66,66,36274,29782,36274,26943,324,165,414,174,414,165,414,34719,432,192,441,201,441,192,441,34719,432,165,441,174,441,165,441,34719,432,36051,441,36051,441,36051,441,34719,432,192,414,174,414,192,414,34719,432,192,36273,36303,192,192,36273,34719,432,174,174,174,36274,36298,36274,34719,432,36051,36273,36051,36274,36051,36273,26943,243,489,252,498,252,489,252,507,270,516,279,525,279,516,279,534,270,489,279,498,279,489,279,507,270,543,279,552,279,543,279,561,270,516,252,498,252,516,252,507,270,516,306,552,306,516,306,534,270,543,306,498,306,543,306,507,270,543,306,552,306,543,306,26943,324,570,333,579,333,570,333,588,351,597,360,606,360,597,360,615,351,570,360,579,360,570,360,588,351,624,360,633,360,624,360,642,351,597,333,579,333,597,333,588,351,597,387,633,387,597,387,615,351,624,387,579,387,624,387,588,351,624,387,633,387,624,387,26943,324,489,333,498,333,489,333,507,351,516,360,525,360,516,360,534,351,489,360,498,360,489,360,507,351,543,360,552,360,543,360,561,351,516,333,498,333,516,333,507,351,516,387,552,387,516,387,534,351,543,387,498,387,543,387,507,351,543,387,552,387,543,387,26943,324,651,333,660,333,651,333,669,351,678,360,687,360,678,360,696,351,651,360,660,360,651,360,669,351,705,360,714,360,705,360,723,351,678,333,660,333,678,333,669,351,678,387,714,387,678,387,696,351,705,387,660,387,705,387,669,351,705,387,714,387,705,387,26943,324,570,252,498,252,570,252,507,351,597,279,525,279,597,279,534,351,570,279,498,279,570,279,507,351,624,279,552,279,624,279,561,351,597,252,498,252,597,252,507,351,597,306,552,306,597,306,534,351,624,306,498,306,624,306,507,351,624,306,552,306,624,306,26943,324,570,414,660,414,570,414,588,351,597,441,687,441,597,441,615,351,570,441,660,441,570,441,588,351,624,441,714,441,624,441,642,351,597,414,660,414,597,414,588,351,597,468,714,468,597,468,615,351,624,468,660,468,624,468,588,351,624,468,714,468,624,468,26943,324,651,414,498,414,651,414,507,351,678,441,525,441,678,441,534,351,651,441,498,441,651,441,507,351,705,441,552,441,705,441,561,351,678,414,498,414,678,414,507,351,678,468,552,468,678,468,534,351,705,468,498,468,705,468,507,351,705,468,552,468,705,468,26943,324,651,414,660,414,651,414,34719,351,678,441,687,441,678,441,34719,351,651,441,660,441,651,441,34719,351,705,441,714,441,705,441,34719,351,678,414,660,414,678,414,34719,351,678,468,714,468,678,468,34719,351,705,468,660,468,705,468,34719,351,705,468,714,468,705,468,26943,324,570,333,579,333,570,333,588,270,516,279,525,279,516,279,534,270,570,279,579,279,570,279,588,270,543,279,552,279,543,279,561,270,516,333,579,333,516,333,588,270,516,306,552,306,516,306,534,270,543,306,579,306,543,306,588,270,543,306,552,306,543,306,26943,324,570,333,579,333,570,333,588,432,678,441,687,441,678,441,696,432,570,441,579,441,570,441,588,432,624,441,633,441,624,441,642,432,678,333,579,333,678,333,588,432,678,387,633,387,678,387,696,432,624,387,579,387,624,387,588,432,624,387,633,387,624,387,26943,324,651,333,660,333,651,333,669,432,516,441,525,441,516,441,534,432,651,441,660,441,651,441,669,432,543,441,552,441,543,441,561,432,516,333,660,333,516,333,669,432,516,387,552,387,516,387,534,432,543,387,660,387,543,387,669,432,543,387,552,387,543,387,26943,324,651,333,660,333,651,333,669,432,678,441,687,441,678,441,696,432,651,441,660,441,651,441,669,432,36051,441,36051,441,36051,441,36015,432,678,333,660,333,678,333,669,432,678,387,696,387,678,387,696,432,660,387,660,387,669,387,669,432,36051,387,36051,387,36051,387,26943,324,570,414,660,414,570,414,588,432,678,279,525,279,678,279,534,432,570,279,660,279,570,279,588,432,624,279,552,279,624,279,561,432,678,414,660,414,678,414,588,432,678,306,552,306,678,306,534,432,624,306,660,306,624,306,588,432,624,306,552,306,624,306,26943,324,570,414,660,414,570,414,588,432,678,441,687,441,678,441,642,432,570,441,660,441,570,441,588,432,624,441,642,441,624,441,642,432,678,414,660,414,678,414,588,432,678,36273,36273,678,678,36273,22191,432,624,660,660,624,624,588,588,432,624,36273,29787,624,624,36273,26943,324,651,414,660,414,651,414,534,432,678,441,525,441,678,441,534,432,651,441,660,441,651,441,561,432,552,441,552,441,561,441,561,432,678,414,660,414,678,414,534,432,678,552,552,678,678,534,534,432,660,660,660,36274,36274,36274,22186,432,552,552,552,36274,29782,36274,26943,324,651,414,660,414,651,414,34719,432,678,441,687,441,678,441,34719,432,651,441,660,441,651,441,34719,432,36051,441,36051,441,36051,441,34719,432,678,414,660,414,678,414,34719,432,678,36273,36303,678,678,36273,34719,432,660,660,660,36274,36298,36274,34719,432,36051,36273,36051,36274,36051,36273,26943]

theorem t6_1_len : t6_1.length = 2048 := by decide +kernel

theorem t6_1_ok : checkFrom 6 2048 t6_1 = true := by decide +kernel

def t6_2 : List Nat :=
  [243,246,9,12,9,246,9,21,270,273,36,39,36,273,36,48,270,246,36,12,36,246,36,21,270,300,36,66,36,300,36,75,270,273,9,12,9,273,9,21,270,273,63,66,63,273,63,48,270,300,63,12,63,300,63,21,270,300,63,66,63,300,63,26943,324,327,90,93,90,327,90,102,351,354,117,120,117,354,117,129,351,327,117,93,117,327,117,102,351,381,117,147,117,381,117,156,351,354,90,93,90,354,90,102,351,354,144,147,144,354,144,129,351,381,144,93,144,381,144,102,351,381,144,147,144,381,144,26943,324,246,90,12,90,246,90,21,351,273,117,39,117,273,117,48,351,246,117,12,117,246,117,21,351,300,117,66,117,300,117,75,351,273,90,12,90,273,90,21,351,273,144,66,144,273,144,48,351,300,144,12,144,300,144,21,351,300,144,66,144,300,144,26943,324,408,90,174,90,408,90,183,351,435,117,201,117,435,117,210,351,408,117,174,117,408,117,183,351,462,117,228,117,462,117,237,351,435,90,174,90,435,90,183,351,435,144,228,144,435,144,210,351,462,144,174,144,462,144,183,351,462,144,228,144,462,144,26943,324,327,9,12,9,327,9,21,351,354,36,39,36,354,36,48,351,327,36,12,36,327,36,21,351,381,36,66,36,381,36,75,351,354,9,12,9,354,9,21,351,354,63,66,63,354,63,48,351,381,63,12,63,381,63,21,351,381,63,66,63,381,63,26943,324,327,171,174,171,327,171,102,351,354,198,201,198,354,198,129,351,327,198,174,198,327,198,102,351,381,198,228,198,381,198,156,351,354,171,174,171,354,171,102,351,354,225,228,225,354,225,129,351,381,225,174,225,381,225,102,351,381,225,228,225,381,225,26943,324,408,171,12,171,408,171,21,351,435,198,39,198,435,198,48,351,408,198,12,198,408,198,21,351,462,198,66,198,462,198,75,351,435,171,12,171,435,171,21,351,435,225,66,225,435,225,48,351,462,225,12,225,462,225,21,351,462,225,66,225,462,225,26943,324,408,171,174,171,408,171,34719,351,435,198,201,198,435,198,34719,351,408,198,174,198,408,198,34719,351,462,198,228,198,462,198,34719,351,435,171,174,171,435,171,34719,351,435,225,228,225,435,225,34719,351,462,225,174,225,462,225,34719,351,462,225,228,225,462,225,26943,324,327,90,93,90,327,90,102,270,273,36,39,36,273,36,48,270,327,36,93,36,327,36,102,270,300,36,66,36,300,36,75,270,273,90,93,90,273,90,102,270,273,63,66,63,273,63,48,270,300,63,93,63,300,63,102,270,300,63,66,63,300,63,26943,324,327,90,93,90,327,90,102,432,435,198,201,198,435,198,210,432,327,198,93,198,327,198,102,432,381,198,147,198,381,198,156,432,435,90,93,90,435,90,102,432,435,144,147,144,435,144,210,432,381,144,93,144,381,144,102,432,381,144,147,144,381,144,26943,324,408,90,174,90,408,90,183,432,273,198,39,198,273,198,48,432,408,198,174,198,408,198,183,432,300,198,66,198,300,198,75,432,273,90,174,90,273,90,183,432,273,144,66,144,273,144,48,432,300,144,174,144,300,144,183,432,300,144,66,144,300,144,26943,324,408,90,174,90,408,90,183,432,435,198,201,198,435,198,210,432,408,198,174,198,408,198,183,432,36051,198,36051,198,36051,198,36015,432,435,90,174,90,435,90,183,432,435,144,210,144,435,144,210,432,174,144,174,144,183,144,183,432,36051,144,36051,144,36051,144,26943,324,327,171,174,171,327,171,102,432,435,36,39,36,435,36,48,432,327,36,174,36,327,36,102,432,381,36,66,36,381,36,75,432,435,171,174,171,435,171,102,432,435,63,66,63,435,63,48,432,381,63,174,63,381,63,102,432,381,63,66,63,381,63,26943,324,327,171,174,171,327,171,102,432,435,198,201,198,435,198,156,432,327,198,174,198,327,198,102,432,381,198,156,198,381,198,156,432,435,171,174,171,435,171,102,432,435,36273,36273,435,435,36273,22191,432,381,174,174,381,381,102,102,432,381,36273,29787,381,381,36273,26943,324,408,171,174,171,408,171,48,432,435,198,39,198,435,198,48,432,408,198,174,198,408,198,75,432,66,198,66,198,75,198,75,432,435,171,174,171,435,171,48,432,435,66,66,435,435,48,48,432,174,174,174,36274,36274,36274,22186,432,66,66,66,36274,29782,36274,26943,324,408,171,174,171,408,171,34719,432,435,198,201,198,435,198,34719,432,408,198,174,198,408,198,34719,432,36051,198,36051,198,36051,198,34719,432,435,171,174,171,435,171,34719,432,435,36273,36303,435,435,36273,34719,432,174,174,174,36274,36298,36274,34719,432,36051,36273,36051,36274,36051,36273,26943,243,246,495,498,495,246,495,264,270,273,522,525,522,273,522,291,270,246,522,498,522,246,522,264,270,300,522,552,522,300,522,318,270,273,495,498,495,273,495,264,270,273,549,552,549,273,549,291,270,300,549,498,549,300,549,264,270,300,549,552,549,300,549,26943,324,327,576,579,576,327,576,345,351,354,603,606,603,354,603,372,351,327,603,579,603,327,603,345,351,381,603,633,603,381,603,399,351,354,576,579,576,354,576,345,351,354,630,633,630,354,630,372,351,381,630,579,630,381,630,345,351,381,630,633,630,381,630,26943,324,246,576,498,576,246,576,264,351,273,603,525,603,273,603,291,351,246,603,498,603,246,603,264,351,300,603,552,603,300,603,318,351,273,576,498,576,273,576,264,351,273,630,552,630,273,630,291,351,300,630,498,630,300,630,264,351,300,630,552,630,300,630,26943,324,408,576,660,576,408,576,426,351,435,603,687,603,435,603,453,351,408,603,660,603,408,603,426,351,462,603,714,603,462,603,480,351,435,576,660,576,435,576,426,351,435,630,714,630,435,630,453,351,462,630,660,630,462,630,426,351,462,630,714,630,462,630,26943,324,327,495,498,495,327,495,264,351,354,522,525,522,354,522,291,351,327,522,498,522,327,522,264,351,381,522,552,522,381,522,318,351,354,495,498,495,354,495,264,351,354,549,552,549,354,549,291,351,381,549,498,549,381,549,264,351,381,549,552,549,381,549,26943,324,327,657,660,657,327,657,345,351,354,684,687,684,354,684,372,351,327,684,660,684,327,684,345,351,381,684,714,684,381,684,399,351,354,657,660,657,354,657,345,351,354,711,714,711,354,711,372,351,381,711,660,711,381,711,345,351,381,711,714,711,381,711,26943,324,408,657,498,657,408,657,264,351,435,684,525,684,435,684,291,351,408,684,498,684,408,684,264,351,462,684,552,684,462,684,318,351,435,657,498,657,435,657,264,351,435,711,552,711,435,711,291,351,462,711,498,711,462,711,264,351,462,711,552,711,462,711,26943,324,408,657,660,657,408,657,34719,351,435,684,687,684,435,684,34719,351,408,684,660,684,408,684,34719,351,462,684,714,684,462,684,34719,351,435,657,660,657,435,657,34719,351,435,711,714,711,435,711,34719,351,462,711,660,711,462,711,34719,351,462,711,714,711,462,711,26943,324,327,576,579,576,327,576,345,270,273,522,525,522,273,522,291,270,327,522,579,522,327,522,345,270,300,522,552,522,300,522,318,270,273,576,579,576,273,576,345,270,273,549,552,549,273,549,291,270,300,549,579,549,300,549,345,270,300,549,552,549,300,549,26943,324,327,576,579,576,327,576,345,432,435,684,687,684,435,684,453,432,327,684,579,684,327,684,345,432,381,684,633,684,381,684,399,432,435,576,579,576,435,576,345,432,435,630,633,630,435,630,453,432,381,630,579,630,381,630,345,432,381,630,633,630,381,630,26943,324,408,576,660,576,408,576,426,432,273,684,525,684,273,684,291,432,408,684,660,684,408,684,426,432,300,684,552,684,300,684,318,432,273,576,660,576,273,576,426,432,273,630,552,630,273,630,291,432,300,630,660,630,300,630,426,432,300,630,552,630,300,630,26943,324,408,576,660,576,408,576,426,432,435,684,687,684,435,684,453,432,408,684,660,684,408,684,426,432,36051,684,36051,684,36051,684,36015,432,435,576,660,576,435,576,426,432,435,630,453,630,435,630,453,432,660,630,660,630,426,630,426,432,36051,630,36051,630,36051,630,26943,324,327,657,660,657,327,657,345,432,435,522,525,522,435,522,291,432,327,522,660,522,327,522,345,432,381,522,552,522,381,522,318,432,435,657,660,657,435,657,345,432,435,549,552,549,435,549,291,432,381,549,660,549,381,549,345,432,381,549,552,549,381,549,26943,324,327,657,660,657,327,657,345,432,435,684,687,684,435,684,399,432,327,684,660,684,327,684,345,432,381,684,399,684,381,684,399,432,435,657,660,657,435,657,345,432,435,36273,36273,435,435,36273,22191,432,381,660,660,381,381,345,345,432,381,36273,29787,381,381,36273,26943,324,408,657,660,657,408,657,291,432,435,684,525,684,435,684,291,432,408,684,660,684,408,684,318,432,552,684,552,684,318,684,318,432,435,657,660,657,435,657,291,432,435,552,552,435,435,291,291,432,660,660,660,36274,36274,36274,22186,432,552,552,552,36274,29782,36274,26943,324,408,657,660,657,408,657,34719,432,435,684,687,684,435,684,34719,432,408,684,660,684,408,684,34719,432,36051,684,36051,684,36051,684,34719,432,435,657,660,657,435,657,34719,432,435,36273,36303,435,435,36273,34719,432,660,660,660,36274,36298,36274,34719,432,36051,36273,36051,36274,36051,36273,26943]

theorem t6_2_len : t6_2.length = 2048 := by decide +kernel

theorem t6_2_ok : checkFrom 6 4096 t6_2 = true := by decide +kernel

def t6_3 : List Nat :=
  [243,489,495,12,495,489,495,21,270,516,522,39,522,516,522,48,270,489,522,12,522,489,522,21,270,543,522,66,522,543,522,75,270,516,495,12,495,516,495,21,270,516,549,66,549,516,549,48,270,543,549,12,549,543,549,21,270,543,549,66,549,543,549,26943,324,570,576,93,576,570,576,102,351,597,603,120,603,597,603,129,351,570,603,93,603,570,603,102,351,624,603,147,603,624,603,156,351,597,576,93,576,597,576,102,351,597,630,147,630,597,630,129,351,624,630,93,630,624,630,102,351,624,630,147,630,624,630,26943,324,489,576,12,576,489,576,21,351,516,603,39,603,516,603,48,351,489,603,12,603,489,603,21,351,543,603,66,603,543,603,75,351,516,576,12,576,516,576,21,351,516,630,66,630,516,630,48,351,543,630,12,630,543,630,21,351,543,630,66,630,543,630,26943,324,651,576,174,576,651,576,183,351,678,603,201,603,678,603,210,351,651,603,174,603,651,603,183,351,705,603,228,603,705,603,237,351,678,576,174,576,678,576,183,351,678,630,228,630,678,630,210,351,705,630,174,630,705,630,183,351,705,630,228,630,705,630,26943,324,570,495,12,495,570,495,21,351,597,522,39,522,597,522,48,351,570,522,12,522,570,522,21,351,624,522,66,522,624,522,75,351,597,495,12,495,597,495,21,351,597,549,66,549,597,549,48,351,624,549,12,549,624,549,21,351,624,549,66,549,624,549,26943,324,570,657,174,657,570,657,102,351,597,684,201,684,597,684,129,351,570,684,174,684,570,684,102,351,624,684,228,684,624,684,156,351,597,657,174,657,597,657,102,351,597,711,228,711,597,711,129,351,624,711,174,711,624,711,102,351,624,711,228,711,624,711,26943,324,651,657,12,657,651,657,21,351,678,684,39,684,678,684,48,351,651,684,12,684,651,684,21,351,705,684,66,684,705,684,75,351,678,657,12,657,678,657,21,351,678,711,66,711,678,711,48,351,705,711,12,711,705,711,21,351,705,711,66,711,705,711,26943,324,651,657,174,657,651,657,34719,351,678,684,201,684,678,684,34719,351,651,684,174,684,651,684,34719,351,705,684,228,684,705,684,34719,351,678,657,174,657,678,657,34719,351,678,711,228,711,678,711,34719,351,705,711,174,711,705,711,34719,351,705,711,228,711,705,711,26943,324,570,576,93,576,570,576,102,270,516,522,39,522,516,522,48,270,570,522,93,522,570,522,102,270,543,522,66,522,543,522,75,270,516,576,93,576,516,576,102,270,516,549,66,549,516,549,48,270,543,549,93,549,543,549,102,270,543,549,66,549,543,549,26943,324,570,576,93,576,570,576,102,432,678,684,201,684,678,684,210,432,570,684,93,684,570,684,102,432,624,684,147,684,624,684,156,432,678,576,93,576,678,576,102,432,678,630,147,630,678,630,210,432,624,630,93,630,624,630,102,432,624,630,147,630,624,630,26943,324,651,576,174,576,651,576,183,432,516,684,39,684,516,684,48,432,651,684,174,684,651,684,183,432,543,684,66,684,543,684,75,432,516,576,174,576,516,576,183,432,516,630,66,630,516,630,48,432,543,630,174,630,543,630,183,432,543,630,66,630,543,630,26943,324,651,576,174,576,651,576,183,432,678,684,201,684,678,684,210,432,651,684,174,684,651,684,183,432,36051,684,36051,684,36051,684,36015,432,678,576,174,576,678,576,183,432,678,630,210,630,678,630,210,432,174,630,174,630,183,630,183,432,36051,630,36051,630,36051,630,26943,324,570,657,174,657,570,657,102,432,678,522,39,522,678,522,48,432,570,522,174,522,570,522,102,432,624,522,66,522,624,522,75,432,678,657,174,657,678,657,102,432,678,549,66,549,678,549,48,432,624,549,174,549,624,549,102,432,624,549,66,549,624,549,26943,324,570,657,174,657,570,657,102,432,678,684,201,684,678,684,156,432,570,684,174,684,570,684,102,432,624,684,156,684,624,684,156,432,678,657,174,657,678,657,102,432,678,36273,36273,678,678,36273,22191,432,624,174,174,624,624,102,102,432,624,36273,29787,624,624,36273,26943,324,651,657,174,657,651,657,48,432,678,684,39,684,678,684,48,432,651,684,174,684,651,684,75,432,66,684,66,684,75,684,75,432,678,657,174,657,678,657,48,432,678,66,66,678,678,48,48,432,174,174,174,36274,36274,36274,22186,432,66,66,66,36274,29782,36274,26943,324,651,657,174,657,651,657,34719,432,678,684,201,684,678,684,34719,432,651,684,174,684,651,684,34719,432,36051,684,36051,684,36051,684,34719,432,678,657,174,657,678,657,34719,432,678,36273,36303,678,678,36273,34719,432,174,174,174,36274,36298,36274,34719,432,36051,36273,36051,36274,36051,36273,26943,243,489,495,498,495,489,495,42495,270,516,522,525,522,516,522,42495,270,489,522,498,522,489,522,42495,270,543,522,552,522,543,522,42495,270,516,495,498,495,516,495,42495,270,516,549,552,549,516,549,42495,270,543,549,498,549,543,549,42495,270,543,549,552,549,543,549,26943,324,570,576,579,576,570,576,42495,351,597,603,606,603,597,603,42495,351,570,603,579,603,570,603,42495,351,624,603,633,603,624,603,42495,351,597,576,579,576,597,576,42495,351,597,630,633,630,597,630,42495,351,624,630,579,630,624,630,42495,351,624,630,633,630,624,630,26943,324,489,576,498,576,489,576,42495,351,516,603,525,603,516,603,42495,351,489,603,498,603,489,603,42495,351,543,603,552,603,543,603,42495,351,516,576,498,576,516,576,42495,351,516,630,552,630,516,630,42495,351,543,630,498,630,543,630,42495,351,543,630,552,630,543,630,26943,324,651,576,660,576,651,576,42495,351,678,603,687,603,678,603,42495,351,651,603,660,603,651,603,42495,351,705,603,714,603,705,603,42495,351,678,576,660,576,678,576,42495,351,678,630,714,630,678,630,42495,351,705,630,660,630,705,630,42495,351,705,630,714,630,705,630,26943,324,570,495,498,495,570,495,42495,351,597,522,525,522,597,522,42495,351,570,522,498,522,570,522,42495,351,624,522,552,522,624,522,42495,351,597,495,498,495,597,495,42495,351,597,549,552,549,597,549,42495,351,624,549,498,549,624,549,42495,351,624,549,552,549,624,549,26943,324,570,657,660,657,570,657,42495,351,597,684,687,684,597,684,42495,351,570,684,660,684,570,684,42495,351,624,684,714,684,624,684,42495,351,597,657,660,657,597,657,42495,351,597,711,714,711,597,711,42495,351,624,711,660,711,624,711,42495,351,624,711,714,711,624,711,26943,324,651,657,498,657,651,657,42495,351,678,684,525,684,678,684,42495,351,651,684,498,684,651,684,42495,351,705,684,552,684,705,684,42495,351,678,657,498,657,678,657,42495,351,678,711,552,711,678,711,42495,351,705,711,498,711,705,711,42495,351,705,711,552,711,705,711,26943,324,651,657,660,657,651,657,34719,351,678,684,687,684,678,684,34719,351,651,684,660,684,651,684,34719,351,705,684,714,684,705,684,34719,351,678,657,660,657,678,657,34719,351,678,711,714,711,678,711,34719,351,705,711,660,711,705,711,34719,351,705,711,714,711,705,711,26943,324,570,576,579,576,570,576,42495,270,516,522,525,522,516,522,42495,270,570,522,579,522,570,522,42495,270,543,522,552,522,543,522,42495,270,516,576,579,576,516,576,42495,270,516,549,552,549,516,549,42495,270,543,549,579,549,543,549,42495,270,543,549,552,549,543,549,26943,324,570,576,579,576,570,576,42495,432,678,684,687,684,678,684,42495,432,570,684,579,684,570,684,42495,432,624,684,633,684,624,684,42495,432,678,576,579,576,678,576,42495,432,678,630,633,630,678,630,42495,432,624,630,579,630,624,630,42495,432,624,630,633,630,624,630,26943,324,651,576,660,576,651,576,42495,432,516,684,525,684,516,684,42495,432,651,684,660,684,651,684,42495,432,543,684,552,684,543,684,42495,432,516,576,660,576,516,576,42495,432,516,630,552,630,516,630,42495,432,543,630,660,630,543,630,42495,432,543,630,552,630,543,630,26943,324,651,576,660,576,651,576,42495,432,678,684,687,684,678,684,42495,432,651,684,660,684,651,684,42495,432,36051,684,36051,684,36051,684,42495,432,678,576,660,576,678,576,42495,432,678,630,42999,630,678,630,42495,432,660,630,660,630,42994,630,42495,432,36051,630,36051,630,36051,630,26943,324,570,657,660,657,570,657,42495,432,678,522,525,522,678,522,42495,432,570,522,660,522,570,522,42495,432,624,522,552,522,624,522,42495,432,678,657,660,657,678,657,42495,432,678,549,552,549,678,549,42495,432,624,549,660,549,624,549,42495,432,624,549,552,549,624,549,26943,324,570,657,660,657,570,657,42495,432,678,684,687,684,678,684,42495,432,570,684,660,684,570,684,42495,432,624,684,43179,684,624,684,42495,432,678,657,660,657,678,657,42495,432,678,36273,36273,678,678,36273,42495,432,624,660,660,624,624,41699,42495,432,624,36273,29787,624,624,36273,26943,324,651,657,660,657,651,657,42495,432,678,684,525,684,678,684,42495,432,651,684,660,684,651,684,42495,432,552,684,552,684,43174,684,42495,432,678,657,660,657,678,657,42495,432,678,552,552,678,678,41879,42495,432,660,660,660,36274,36274,36274,42495,432,552,552,552,36274,29782,36274,26943,324,651,657,660,657,651,657,34719,432,678,684,687,684,678,684,34719,432,651,684,660,684,651,684,34719,432,36051,684,36051,684,36051,684,34719,432,678,657,660,657,678,657,34719,432,678,36273,36303,678,678,36273,34719,432,660,660,660,36274,36298,36274,34719,432,36051,36273,36051,36274,36051,36273,26943]

theorem t6_3_len : t6_3.length = 2048 := by decide +kernel

theorem t6_3_ok : checkFrom 6 6144 t6_3 = true := by decide +kernel

def t6_4 : List Nat :=
  [243,246,252,255,252,246,252,264,27,30,36,39,36,30,36,48,27,246,36,255,36,246,36,264,27,57,36,66,36,57,36,75,27,30,252,255,252,30,252,264,27,30,63,66,63,30,63,48,27,57,63,255,63,57,63,264,27,57,63,66,63,57,63,26943,324,327,333,336,333,327,333,345,108,111,117,120,117,111,117,129,108,327,117,336,117,327,117,345,108,138,117,147,117,138,117,156,108,111,333,336,333,111,333,345,108,111,144,147,144,111,144,129,108,138,144,336,144,138,144,345,108,138,144,147,144,138,144,26943,324,246,333,255,333,246,333,264,108,30,117,39,117,30,117,48,108,246,117,255,117,246,117,264,108,57,117,66,117,57,117,75,108,30,333,255,333,30,333,264,108,30,144,66,144,30,144,48,108,57,144,255,144,57,144,264,108,57,144,66,144,57,144,26943,324,408,333,417,333,408,333,426,108,192,117,201,117,192,117,210,108,408,117,417,117,408,117,426,108,219,117,228,117,219,117,237,108,192,333,417,333,192,333,426,108,192,144,228,144,192,144,210,108,219,144,417,144,219,144,426,108,219,144,228,144,219,144,26943,324,327,252,255,252,327,252,264,108,111,36,39,36,111,36,48,108,327,36,255,36,327,36,264,108,138,36,66,36,138,36,75,108,111,252,255,252,111,252,264,108,111,63,66,63,111,63,48,108,138,63,255,63,138,63,264,108,138,63,66,63,138,63,26943,324,327,414,417,414,327,414,345,108,111,198,201,198,111,198,129,108,327,198,417,198,327,198,345,108,138,198,228,198,138,198,156,108,111,414,417,414,111,414,345,108,111,225,228,225,111,225,129,108,138,225,417,225,138,225,345,108,138,225,228,225,138,225,26943,324,408,414,255,414,408,414,264,108,192,198,39,198,192,198,48,108,408,198,255,198,408,198,264,108,219,198,66,198,219,198,75,108,192,414,255,414,192,414,264,108,192,225,66,225,192,225,48,108,219,225,255,225,219,225,264,108,219,225,66,225,219,225,26943,324,408,414,417,414,408,414,34719,108,192,198,201,198,192,198,34719,108,408,198,417,198,408,198,34719,108,219,198,228,198,219,198,34719,108,192,414,417,414,192,414,34719,108,192,225,228,225,192,225,34719,108,219,225,417,225,219,225,34719,108,219,225,228,225,219,225,26943,324,327,333,336,333,327,333,345,27,30,36,39,36,30,36,48,27,327,36,336,36,327,36,345,27,57,36,66,36,57,36,75,27,30,333,336,333,30,333,345,27,30,63,66,63,30,63,48,27,57,63,336,63,57,63,345,27,57,63,66,63,57,63,26943,324,327,333,336,333,327,333,345,189,192,198,201,198,192,198,210,189,327,198,336,198,327,198,345,189,138,198,147,198,138,198,156,189,192,333,336,333,192,333,345,189,192,144,147,144,192,144,210,189,138,144,336,144,138,144,345,189,138,144,147,144,138,144,26943,324,408,333,417,333,408,333,426,189,30,198,39,198,30,198,48,189,408,198,417,198,408,198,426,189,57,198,66,198,57,198,75,189,30,333,417,333,30,333,426,189,30,144,66,144,30,144,48,189,57,144,417,144,57,144,426,189,57,144,66,144,57,144,26943,324,408,333,417,333,408,333,426,189,192,198,201,198,192,198,210,189,408,198,417,198,408,198,426,189,36051,198,36051,198,36051,198,36015,189,192,333,417,333,192,333,426,189,192,144,210,144,192,144,210,189,417,144,417,144,426,144,426,189,36051,144,36051,144,36051,144,26943,324,327,414,417,414,327,414,345,189,192,36,39,36,192,36,48,189,327,36,417,36,327,36,345,189,138,36,66,36,138,36,75,189,192,414,417,414,192,414,345,189,192,63,66,63,192,63,48,189,138,63,417,63,138,63,345,189,138,63,66,63,138,63,26943,324,327,414,417,414,327,414,345,189,192,198,201,198,192,198,156,189,327,198,417,198,327,198,345,189,138,198,156,198,138,198,156,189,192,414,417,414,192,414,345,189,192,36273,36273,192,192,36273,22191,189,138,417,417,138,138,345,345,189,138,36273,29787,138,138,36273,26943,324,408,414,417,414,408,414,48,189,192,198,39,198,192,198,48,189,408,198,417,198,408,198,75,189,66,198,66,198,75,198,75,189,192,414,417,414,192,414,48,189,192,66,66,192,192,48,48,189,417,417,417,36274,36274,36274,22186,189,66,66,66,36274,29782,36274,26943,324,408,414,417,414,408,414,34719,189,192,198,201,198,192,198,34719,189,408,198,417,198,408,198,34719,189,36051,198,36051,198,36051,198,34719,189,192,414,417,414,192,414,34719,189,192,36273,36303,192,192,36273,34719,189,417,417,417,36274,36298,36274,34719,189,36051,36273,36051,36274,36051,36273,26943,243,246,252,255,252,246,252,264,513,516,522,525,522,516,522,534,513,246,522,255,522,246,522,264,513,300,522,309,522,300,522,318,513,516,252,255,252,516,252,264,513,516,306,309,306,516,306,534,513,300,306,255,306,300,306,264,513,300,306,309,306,300,306,26943,324,327,333,336,333,327,333,345,594,597,603,606,603,597,603,615,594,327,603,336,603,327,603,345,594,381,603,390,603,381,603,399,594,597,333,336,333,597,333,345,594,597,387,390,387,597,387,615,594,381,387,336,387,381,387,345,594,381,387,390,387,381,387,26943,324,246,333,255,333,246,333,264,594,516,603,525,603,516,603,534,594,246,603,255,603,246,603,264,594,300,603,309,603,300,603,318,594,516,333,255,333,516,333,264,594,516,387,309,387,516,387,534,594,300,387,255,387,300,387,264,594,300,387,309,387,300,387,26943,324,408,333,417,333,408,333,426,594,678,603,687,603,678,603,696,594,408,603,417,603,408,603,426,594,462,603,471,603,462,603,480,594,678,333,417,333,678,333,426,594,678,387,471,387,678,387,696,594,462,387,417,387,462,387,426,594,462,387,471,387,462,387,26943,324,327,252,255,252,327,252,264,594,597,522,525,522,597,522,534,594,327,522,255,522,327,522,264,594,381,522,309,522,381,522,318,594,597,252,255,252,597,252,264,594,597,306,309,306,597,306,534,594,381,306,255,306,381,306,264,594,381,306,309,306,381,306,26943,324,327,414,417,414,327,414,345,594,597,684,687,684,597,684,615,594,327,684,417,684,327,684,345,594,381,684,471,684,381,684,399,594,597,414,417,414,597,414,345,594,597,468,471,468,597,468,615,594,381,468,417,468,381,468,345,594,381,468,471,468,381,468,26943,324,408,414,255,414,408,414,264,594,678,684,525,684,678,684,534,594,408,684,255,684,408,684,264,594,462,684,309,684,462,684,318,594,678,414,255,414,678,414,264,594,678,468,309,468,678,468,534,594,462,468,255,468,462,468,264,594,462,468,309,468,462,468,26943,324,408,414,417,414,408,414,34719,594,678,684,687,684,678,684,34719,594,408,684,417,684,408,684,34719,594,462,684,471,684,462,684,34719,594,678,414,417,414,678,414,34719,594,678,468,471,468,678,468,34719,594,462,468,417,468,462,468,34719,594,462,468,471,468,462,468,26943,324,327,333,336,333,327,333,345,513,516,522,525,522,516,522,534,513,327,522,336,522,327,522,345,513,300,522,309,522,300,522,318,513,516,333,336,333,516,333,345,513,516,306,309,306,516,306,534,513,300,306,336,306,300,306,345,513,300,306,309,306,300,306,26943,324,327,333,336,333,327,333,345,675,678,684,687,684,678,684,696,675,327,684,336,684,327,684,345,675,381,684,390,684,381,684,399,675,678,333,336,333,678,333,345,675,678,387,390,387,678,387,696,675,381,387,336,387,381,387,345,675,381,387,390,387,381,387,26943,324,408,333,417,333,408,333,426,675,516,684,525,684,516,684,534,675,408,684,417,684,408,684,426,675,300,684,309,684,300,684,318,675,516,333,417,333,516,333,426,675,516,387,309,387,516,387,534,675,300,387,417,387,300,387,426,675,300,387,309,387,300,387,26943,324,408,333,417,333,408,333,426,675,678,684,687,684,678,684,696,675,408,684,417,684,408,684,426,675,36051,684,36051,684,36051,684,36015,675,678,333,417,333,678,333,426,675,678,387,696,387,678,387,696,675,417,387,417,387,426,387,426,675,36051,387,36051,387,36051,387,26943,324,327,414,417,414,327,414,345,675,678,522,525,522,678,522,534,675,327,522,417,522,327,522,345,675,381,522,309,522,381,522,318,675,678,414,417,414,678,414,345,675,678,306,309,306,678,306,534,675,381,306,417,306,381,306,345,675,381,306,309,306,381,306,26943,324,327,414,417,414,327,414,345,675,678,684,687,684,678,684,399,675,327,684,417,684,327,684,345,675,381,684,399,684,381,684,399,675,678,414,417,414,678,414,345,675,678,36273,36273,678,678,36273,22191,675,381,417,417,381,381,345,345,675,381,36273,29787,381,381,36273,26943,324,408,414,417,414,408,414,534,675,678,684,525,684,678,684,534,675,408,684,417,684,408,684,318,675,309,684,309,684,318,684,318,675,678,414,417,414,678,414,534,675,678,309,309,678,678,534,534,675,417,417,417,36274,36274,36274,22186,675,309,309,309,36274,29782,36274,26943,324,408,414,417,414,408,414,34719,675,678,684,687,684,678,684,34719,675,408,684,417,684,408,684,34719,675,36051,684,36051,684,36051,684,34719,675,678,414,417,414,678,414,34719,675,678,36273,36303,678,678,36273,34719,675,417,417,417,36274,36298,36274,34719,675,36051,36273,36051,36274,36051,36273,26943]

theorem t6_4_len : t6_4.length = 2048 := by decide +kernel

theorem t6_4_ok : checkFrom 6 8192 t6_4 = true := by decide +kernel

def t6_5 : List Nat :=
  [243,489,252,498,252,489,252,507,513,30,522,39,522,30,522,48,513,489,522,498,522,489,522,507,513,57,522,66,522,57,522,75,513,30,252,498,252,30,252,507,513,30,306,66,306,30,306,48,513,57,306,498,306,57,306,507,513,57,306,66,306,57,306,26943,324,570,333,579,333,570,333,588,594,111,603,120,603,111,603,129,594,570,603,579,603,570,603,588,594,138,603,147,603,138,603,156,594,111,333,579,333,111,333,588,594,111,387,147,387,111,387,129,594,138,387,579,387,138,387,588,594,138,387,147,387,138,387,26943,324,489,333,498,333,489,333,507,594,30,603,39,603,30,603,48,594,489,603,498,603,489,603,507,594,57,603,66,603,57,603,75,594,30,333,498,333,30,333,507,594,30,387,66,387,30,387,48,594,57,387,498,387,57,387,507,594,57,387,66,387,57,387,26943,324,651,333,660,333,651,333,669,594,192,603,201,603,192,603,210,594,651,603,660,603,651,603,669,594,219,603,228,603,219,603,237,594,192,333,660,333,192,333,669,594,192,387,228,387,192,387,210,594,219,387,660,387,219,387,669,594,219,387,228,387,219,387,26943,324,570,252,498,252,570,252,507,594,111,522,39,522,111,522,48,594,570,522,498,522,570,522,507,594,138,522,66,522,138,522,75,594,111,252,498,252,111,252,507,594,111,306,66,306,111,306,48,594,138,306,498,306,138,306,507,594,138,306,66,306,138,306,26943,324,570,414,660,414,570,414,588,594,111,684,201,684,111,684,129,594,570,684,660,684,570,684,588,594,138,684,228,684,138,684,156,594,111,414,660,414,111,414,588,594,111,468,228,468,111,468,129,594,138,468,660,468,138,468,588,594,138,468,228,468,138,468,26943,324,651,414,498,414,651,414,507,594,192,684,39,684,192,684,48,594,651,684,498,684,651,684,507,594,219,684,66,684,219,684,75,594,192,414,498,414,192,414,507,594,192,468,66,468,192,468,48,594,219,468,498,468,219,468,507,594,219,468,66,468,219,468,26943,324,651,414,660,414,651,414,34719,594,192,684,201,684,192,684,34719,594,651,684,660,684,651,684,34719,594,219,684,228,684,219,684,34719,594,192,414,660,414,192,414,34719,594,192,468,228,468,192,468,34719,594,219,468,660,468,219,468,34719,594,219,468,228,468,219,468,26943,324,570,333,579,333,570,333,588,513,30,522,39,522,30,522,48,513,570,522,579,522,570,522,588,513,57,522,66,522,57,522,75,513,30,333,579,333,30,333,588,513,30,306,66,306,30,306,48,513,57,306,579,306,57,306,588,513,57,306,66,306,57,306,26943,324,570,333,579,333,570,333,588,675,192,684,201,684,192,684,210,675,570,684,579,684,570,684,588,675,138,684,147,684,138,684,156,675,192,333,579,333,192,333,588,675,192,387,147,387,192,387,210,675,138,387,579,387,138,387,588,675,138,387,147,387,138,387,26943,324,651,333,660,333,651,333,669,675,30,684,39,684,30,684,48,675,651,684,660,684,651,684,669,675,57,684,66,684,57,684,75,675,30,333,660,333,30,333,669,675,30,387,66,387,30,387,48,675,57,387,660,387,57,387,669,675,57,387,66,387,57,387,26943,324,651,333,660,333,651,333,669,675,192,684,201,684,192,684,210,675,651,684,660,684,651,684,669,675,36051,684,36051,684,36051,684,36015,675,192,333,660,333,192,333,669,675,192,387,210,387,192,387,210,675,660,387,660,387,669,387,669,675,36051,387,36051,387,36051,387,26943,324,570,414,660,414,570,414,588,675,192,522,39,522,192,522,48,675,570,522,660,522,570,522,588,675,138,522,66,522,138,522,75,675,192,414,660,414,192,414,588,675,192,306,66,306,192,306,48,675,138,306,660,306,138,306,588,675,138,306,66,306,138,306,26943,324,570,414,660,414,570,414,588,675,192,684,201,684,192,684,156,675,570,684,660,684,570,684,588,675,138,684,156,684,138,684,156,675,192,414,660,414,192,414,588,675,192,36273,36273,192,192,36273,22191,675,138,660,660,138,138,588,588,675,138,36273,29787,138,138,36273,26943,324,651,414,660,414,651,414,48,675,192,684,39,684,192,684,48,675,651,684,660,684,651,684,75,675,66,684,66,684,75,684,75,675,192,414,660,414,192,414,48,675,192,66,66,192,192,48,48,675,660,660,660,36274,36274,36274,22186,675,66,66,66,36274,29782,36274,26943,324,651,414,660,414,651,414,34719,675,192,684,201,684,192,684,34719,675,651,684,660,684,651,684,34719,675,36051,684,36051,684,36051,684,34719,675,192,414,660,414,192,414,34719,675,192,36273,36303,192,192,36273,34719,675,660,660,660,36274,36298,36274,34719,675,36051,36273,36051,36274,36051,36273,26943,243,489,252,498,252,489,252,507,513,516,522,525,522,516,522,534,513,489,522,498,522,489,522,507,513,43827,522,43827,522,43827,522,43791,513,516,252,498,252,516,252,507,513,516,306,534,306,516,306,534,513,498,306,498,306,507,306,507,513,43827,306,43827,306,43827,306,26943,324,570,333,579,333,570,333,588,594,597,603,606,603,597,603,615,594,570,603,579,603,570,603,588,594,43827,603,43827,603,43827,603,43791,594,597,333,579,333,597,333,588,594,597,387,615,387,597,387,615,594,579,387,579,387,588,387,588,594,43827,387,43827,387,43827,387,26943,324,489,333,498,333,489,333,507,594,516,603,525,603,516,603,534,594,489,603,498,603,489,603,507,594,43827,603,43827,603,43827,603,43791,594,516,333,498,333,516,333,507,594,516,387,534,387,516,387,534,594,498,387,498,387,507,387,507,594,43827,387,43827,387,43827,387,26943,324,651,333,660,333,651,333,669,594,678,603,687,603,678,603,696,594,651,603,660,603,651,603,669,594,43827,603,43827,603,43827,603,43791,594,678,333,660,333,678,333,669,594,678,387,696,387,678,387,696,594,660,387,660,387,669,387,669,594,43827,387,43827,387,43827,387,26943,324,570,252,498,252,570,252,507,594,597,522,525,522,597,522,534,594,570,522,498,522,570,522,507,594,43827,522,43827,522,43827,522,43791,594,597,252,498,252,597,252,507,594,597,306,534,306,597,306,534,594,498,306,498,306,507,306,507,594,43827,306,43827,306,43827,306,26943,324,570,414,660,414,570,414,588,594,597,684,687,684,597,684,615,594,570,684,660,684,570,684,588,594,43827,684,43827,684,43827,684,43791,594,597,414,660,414,597,414,588,594,597,468,615,468,597,468,615,594,660,468,660,468,588,468,588,594,43827,468,43827,468,43827,468,26943,324,651,414,498,414,651,414,507,594,678,684,525,684,678,684,534,594,651,684,498,684,651,684,507,594,43827,684,43827,684,43827,684,43791,594,678,414,498,414,678,414,507,594,678,468,534,468,678,468,534,594,498,468,498,468,507,468,507,594,43827,468,43827,468,43827,468,26943,324,651,414,660,414,651,414,34719,594,678,684,687,684,678,684,34719,594,651,684,660,684,651,684,34719,594,43827,684,43827,684,43827,684,34719,594,678,414,660,414,678,414,34719,594,678,468,44079,468,678,468,34719,594,660,468,660,468,44074,468,34719,594,43827,468,43827,468,43827,468,26943,324,570,333,579,333,570,333,588,513,516,522,525,522,516,522,534,513,570,522,579,522,570,522,588,513,43827,522,43827,522,43827,522,43791,513,516,333,579,333,516,333,588,513,516,306,534,306,516,306,534,513,579,306,579,306,588,306,588,513,43827,306,43827,306,43827,306,26943,324,570,333,579,333,570,333,588,675,678,684,687,684,678,684,696,675,570,684,579,684,570,684,588,675,43827,684,43827,684,43827,684,43791,675,678,333,579,333,678,333,588,675,678,387,696,387,678,387,696,675,579,387,579,387,588,387,588,675,43827,387,43827,387,43827,387,26943,324,651,333,660,333,651,333,669,675,516,684,525,684,516,684,534,675,651,684,660,684,651,684,669,675,43827,684,43827,684,43827,684,43791,675,516,333,660,333,516,333,669,675,516,387,534,387,516,387,534,675,660,387,660,387,669,387,669,675,43827,387,43827,387,43827,387,26943,324,651,333,660,333,651,333,669,675,678,684,687,684,678,684,696,675,651,684,660,684,651,684,669,675,36051,684,36051,684,36051,684,36015,675,678,333,660,333,678,333,669,675,678,387,696,387,678,387,696,675,660,387,660,387,669,387,669,675,36051,387,36051,387,36051,387,26943,324,570,414,660,414,570,414,588,675,678,522,525,522,678,522,534,675,570,522,660,522,570,522,588,675,43827,522,43827,522,43827,522,43791,675,678,414,660,414,678,414,588,675,678,306,534,306,678,306,534,675,660,306,660,306,588,306,588,675,43827,306,43827,306,43827,306,26943,324,570,414,660,414,570,414,588,675,678,684,687,684,678,684,44439,675,570,684,660,684,570,684,588,675,43827,684,43827,684,43827,684,43791,675,678,414,660,414,678,414,588,675,678,36273,36273,678,678,36273,22191,675,660,660,660,588,588,588,588,675,43827,36273,43827,41484,43827,36273,26943,324,651,414,660,414,651,414,534,675,678,684,525,684,678,684,534,675,651,684,660,684,651,684,44434,675,43827,684,43827,684,43827,684,43791,675,678,414,660,414,678,414,534,675,678,534,534,678,678,534,534,675,660,660,660,36274,36274,36274,22186,675,43827,41844,43827,36274,43827,36274,26943,324,651,414,660,414,651,414,34719,675,678,684,687,684,678,684,34719,675,651,684,660,684,651,684,34719,675,36051,684,36051,684,36051,684,34719,675,678,414,660,414,678,414,34719,675,678,36273,36303,678,678,36273,34719,675,660,660,660,36274,36298,36274,34719,675,36051,36273,36051,36274,36051,36273,26943]

theorem t6_5_len : t6_5.length = 2048 := by decide +kernel

theorem t6_5_ok : checkFrom 6 10240 t6_5 = true := by decide +kernel

def t6_6 : List Nat :=
  [243,246,495,498,495,246,495,264,513,516,36,39,36,516,36,48,513,246,36,498,36,246,36,264,513,300,36,66,36,300,36,75,513,516,495,498,495,516,495,264,513,516,63,66,63,516,63,48,513,300,63,498,63,300,63,264,513,300,63,66,63,300,63,26943,324,327,576,579,576,327,576,345,594,597,117,120,117,597,117,129,594,327,117,579,117,327,117,345,594,381,117,147,117,381,117,156,594,597,576,579,576,597,576,345,594,597,144,147,144,597,144,129,594,381,144,579,144,381,144,345,594,381,144,147,144,381,144,26943,324,246,576,498,576,246,576,264,594,516,117,39,117,516,117,48,594,246,117,498,117,246,117,264,594,300,117,66,117,300,117,75,594,516,576,498,576,516,576,264,594,516,144,66,144,516,144,48,594,300,144,498,144,300,144,264,594,300,144,66,144,300,144,26943,324,408,576,660,576,408,576,426,594,678,117,201,117,678,117,210,594,408,117,660,117,408,117,426,594,462,117,228,117,462,117,237,594,678,576,660,576,678,576,426,594,678,144,228,144,678,144,210,594,462,144,660,144,462,144,426,594,462,144,228,144,462,144,26943,324,327,495,498,495,327,495,264,594,597,36,39,36,597,36,48,594,327,36,498,36,327,36,264,594,381,36,66,36,381,36,75,594,597,495,498,495,597,495,264,594,597,63,66,63,597,63,48,594,381,63,498,63,381,63,264,594,381,63,66,63,381,63,26943,324,327,657,660,657,327,657,345,594,597,198,201,198,597,198,129,594,327,198,660,198,327,198,345,594,381,198,228,198,381,198,156,594,597,657,660,657,597,657,345,594,597,225,228,225,597,225,129,594,381,225,660,225,381,225,345,594,381,225,228,225,381,225,26943,324,408,657,498,657,408,657,264,594,678,198,39,198,678,198,48,594,408,198,498,198,408,198,264,594,462,198,66,198,462,198,75,594,678,657,498,657,678,657,264,594,678,225,66,225,678,225,48,594,462,225,498,225,462,225,264,594,462,225,66,225,462,225,26943,324,408,657,660,657,408,657,34719,594,678,198,201,198,678,198,34719,594,408,198,660,198,408,198,34719,594,462,198,228,198,462,198,34719,594,678,657,660,657,678,657,34719,594,678,225,228,225,678,225,34719,594,462,225,660,225,462,225,34719,594,462,225,228,225,462,225,26943,324,327,576,579,576,327,576,345,513,516,36,39,36,516,36,48,513,327,36,579,36,327,36,345,513,300,36,66,36,300,36,75,513,516,576,579,576,516,576,345,513,516,63,66,63,516,63,48,513,300,63,579,63,300,63,345,513,300,63,66,63,300,63,26943,324,327,576,579,576,327,576,345,675,678,198,201,198,678,198,210,675,327,198,579,198,327,198,345,675,381,198,147,198,381,198,156,675,678,576,579,576,678,576,345,675,678,144,147,144,678,144,210,675,381,144,579,144,381,144,345,675,381,144,147,144,381,144,26943,324,408,576,660,576,408,576,426,675,516,198,39,198,516,198,48,675,408,198,660,198,408,198,426,675,300,198,66,198,300,198,75,675,516,576,660,576,516,576,426,675,516,144,66,144,516,144,48,675,300,144,660,144,300,144,426,675,300,144,66,144,300,144,26943,324,408,576,660,576,408,576,426,675,678,198,201,198,678,198,210,675,408,198,660,198,408,198,426,675,36051,198,36051,198,36051,198,36015,675,678,576,660,576,678,576,426,675,678,144,210,144,678,144,210,675,660,144,660,144,426,144,426,675,36051,144,36051,144,36051,144,26943,324,327,657,660,657,327,657,345,675,678,36,39,36,678,36,48,675,327,36,660,36,327,36,345,675,381,36,66,36,381,36,75,675,678,657,660,657,678,657,345,675,678,63,66,63,678,63,48,675,381,63,660,63,381,63,345,675,381,63,66,63,381,63,26943,324,327,657,660,657,327,657,345,675,678,198,201,198,678,198,156,675,327,198,660,198,327,198,345,675,381,198,156,198,381,198,156,675,678,657,660,657,678,657,345,675,678,36273,36273,678,678,36273,22191,675,381,660,660,381,381,345,345,675,381,36273,29787,381,381,36273,26943,324,408,657,660,657,408,657,48,675,678,198,39,198,678,198,48,675,408,198,660,198,408,198,75,675,66,198,66,198,75,198,75,675,678,657,660,657,678,657,48,675,678,66,66,678,678,48,48,675,660,660,660,36274,36274,36274,22186,675,66,66,66,36274,29782,36274,26943,324,408,657,660,657,408,657,34719,675,678,198,201,198,678,198,34719,675,408,198,660,198,408,198,34719,675,36051,198,36051,198,36051,198,34719,675,678,657,660,657,678,657,34719,675,678,36273,36303,678,678,36273,34719,675,660,660,660,36274,36298,36274,34719,675,36051,36273,36051,36274,36051,36273,26943,243,246,495,498,495,246,495,264,513,516,522,525,522,516,522,318,513,246,522,498,522,246,522,264,513,300,522,318,522,300,522,318,513,516,495,498,495,516,495,264,513,516,44049,44049,516,516,44049,23487,513,300,498,498,300,300,264,264,513,300,44049,31083,300,300,44049,26943,324,327,576,579,576,327,576,345,594,597,603,606,603,597,603,399,594,327,603,579,603,327,603,345,594,381,603,399,603,381,603,399,594,597,576,579,576,597,576,345,594,597,44049,44049,597,597,44049,23487,594,381,579,579,381,381,345,345,594,381,44049,31083,381,381,44049,26943,324,246,576,498,576,246,576,264,594,516,603,525,603,516,603,318,594,246,603,498,603,246,603,264,594,300,603,318,603,300,603,318,594,516,576,498,576,516,576,264,594,516,44049,44049,516,516,44049,23487,594,300,498,498,300,300,264,264,594,300,44049,31083,300,300,44049,26943,324,408,576,660,576,408,576,426,594,678,603,687,603,678,603,480,594,408,603,660,603,408,603,426,594,462,603,480,603,462,603,480,594,678,576,660,576,678,576,426,594,678,44049,44049,678,678,44049,23487,594,462,660,660,462,462,426,426,594,462,44049,31083,462,462,44049,26943,324,327,495,498,495,327,495,264,594,597,522,525,522,597,522,318,594,327,522,498,522,327,522,264,594,381,522,318,522,381,522,318,594,597,495,498,495,597,495,264,594,597,44049,44049,597,597,44049,23487,594,381,498,498,381,381,264,264,594,381,44049,31083,381,381,44049,26943,324,327,657,660,657,327,657,345,594,597,684,687,684,597,684,399,594,327,684,660,684,327,684,345,594,381,684,399,684,381,684,399,594,597,657,660,657,597,657,345,594,597,44049,44049,597,597,44049,23487,594,381,660,660,381,381,345,345,594,381,44049,31083,381,381,44049,26943,324,408,657,498,657,408,657,264,594,678,684,525,684,678,684,318,594,408,684,498,684,408,684,264,594,462,684,318,684,462,684,318,594,678,657,498,657,678,657,264,594,678,44049,44049,678,678,44049,23487,594,462,498,498,462,462,264,264,594,462,44049,31083,462,462,44049,26943,324,408,657,660,657,408,657,34719,594,678,684,687,684,678,684,34719,594,408,684,660,684,408,684,34719,594,462,684,35619,684,462,684,34719,594,678,657,660,657,678,657,34719,594,678,44049,44049,678,678,44049,34719,594,462,660,660,462,462,43859,34719,594,462,44049,31083,462,462,44049,26943,324,327,576,579,576,327,576,345,513,516,522,525,522,516,522,318,513,327,522,579,522,327,522,345,513,300,522,318,522,300,522,318,513,516,576,579,576,516,576,345,513,516,44049,44049,516,516,44049,23487,513,300,579,579,300,300,345,345,513,300,44049,31083,300,300,44049,26943,324,327,576,579,576,327,576,345,675,678,684,687,684,678,684,399,675,327,684,579,684,327,684,345,675,381,684,399,684,381,684,399,675,678,576,579,576,678,576,345,675,678,44049,44049,678,678,44049,23487,675,381,579,579,381,381,345,345,675,381,44049,31083,381,381,44049,26943,324,408,576,660,576,408,576,426,675,516,684,525,684,516,684,318,675,408,684,660,684,408,684,426,675,300,684,318,684,300,684,318,675,516,576,660,576,516,576,426,675,516,44049,44049,516,516,44049,23487,675,300,660,660,300,300,426,426,675,300,44049,31083,300,300,44049,26943,324,408,576,660,576,408,576,426,675,678,684,687,684,678,684,36879,675,408,684,660,684,408,684,426,675,36051,684,36051,684,36051,684,36015,675,678,576,660,576,678,576,426,675,678,44049,44049,678,678,44049,23487,675,660,660,660,426,426,426,426,675,36051,44049,36051,42564,36051,44049,26943,324,327,657,660,657,327,657,345,675,678,522,525,522,678,522,318,675,327,522,660,522,327,522,345,675,381,522,318,522,381,522,318,675,678,657,660,657,678,657,345,675,678,44049,44049,678,678,44049,23487,675,381,660,660,381,381,345,345,675,381,44049,31083,381,381,44049,26943,324,327,657,660,657,327,657,345,675,678,684,687,684,678,684,399,675,327,684,660,684,327,684,345,675,381,684,399,684,381,684,399,675,678,657,660,657,678,657,345,675,678,36273,36273,678,678,36273,22191,675,381,660,660,381,381,345,345,675,381,36273,29787,381,381,36273,26943,324,408,657,660,657,408,657,318,675,678,684,525,684,678,684,318,675,408,684,660,684,408,684,318,675,318,684,318,684,318,684,318,675,678,657,660,657,678,657,44399,675,678,44049,44049,678,678,44049,23487,675,660,660,660,36274,36274,36274,22186,675,43104,44049,31083,36274,29782,44049,26943,324,408,657,660,657,408,657,34719,675,678,684,687,684,678,684,34719,675,408,684,660,684,408,684,34719,675,36051,684,36051,684,36051,684,34719,675,678,657,660,657,678,657,34719,675,678,36273,36303,678,678,36273,34719,675,660,660,660,36274,36298,36274,34719,675,36051,36273,36051,36274,36051,36273,26943]

theorem t6_6_len : t6_6.length = 2048 := by decide +kernel

theorem t6_6_ok : checkFrom 6 12288 t6_6 = true := by decide +kernel

def t6_7 : List Nat :=
  [243,489,495,498,495,489,495,48,513,516,522,39,522,516,522,48,513,489,522,498,522,489,522,75,513,66,522,66,522,75,522,75,513,516,495,498,495,516,495,48,513,516,66,66,516,516,48,48,513,498,498,498,44050,44050,44050,23482,513,66,66,66,44050,31078,44050,26943,324,570,576,579,576,570,576,129,594,597,603,120,603,597,603,129,594,570,603,579,603,570,603,156,594,147,603,147,603,156,603,156,594,597,576,579,576,597,576,129,594,597,147,147,597,597,129,129,594,579,579,579,44050,44050,44050,23482,594,147,147,147,44050,31078,44050,26943,324,489,576,498,576,489,576,48,594,516,603,39,603,516,603,48,594,489,603,498,603,489,603,75,594,66,603,66,603,75,603,75,594,516,576,498,576,516,576,48,594,516,66,66,516,516,48,48,594,498,498,498,44050,44050,44050,23482,594,66,66,66,44050,31078,44050,26943,324,651,576,660,576,651,576,210,594,678,603,201,603,678,603,210,594,651,603,660,603,651,603,237,594,228,603,228,603,237,603,237,594,678,576,660,576,678,576,210,594,678,228,228,678,678,210,210,594,660,660,660,44050,44050,44050,23482,594,228,228,228,44050,31078,44050,26943,324,570,495,498,495,570,495,48,594,597,522,39,522,597,522,48,594,570,522,498,522,570,522,75,594,66,522,66,522,75,522,75,594,597,495,498,495,597,495,48,594,597,66,66,597,597,48,48,594,498,498,498,44050,44050,44050,23482,594,66,66,66,44050,31078,44050,26943,324,570,657,660,657,570,657,129,594,597,684,201,684,597,684,129,594,570,684,660,684,570,684,156,594,228,684,228,684,156,684,156,594,597,657,660,657,597,657,129,594,597,228,228,597,597,129,129,594,660,660,660,44050,44050,44050,23482,594,228,228,228,44050,31078,44050,26943,324,651,657,498,657,651,657,48,594,678,684,39,684,678,684,48,594,651,684,498,684,651,684,75,594,66,684,66,684,75,684,75,594,678,657,498,657,678,657,48,594,678,66,66,678,678,48,48,594,498,498,498,44050,44050,44050,23482,594,66,66,66,44050,31078,44050,26943,324,651,657,660,657,651,657,34719,594,678,684,201,684,678,684,34719,594,651,684,660,684,651,684,34719,594,228,684,228,684,35614,684,34719,594,678,657,660,657,678,657,34719,594,678,228,228,678,678,34319,34719,594,660,660,660,44050,44050,44050,34719,594,228,228,228,44050,31078,44050,26943,324,570,576,579,576,570,576,48,513,516,522,39,522,516,522,48,513,570,522,579,522,570,522,75,513,66,522,66,522,75,522,75,513,516,576,579,576,516,576,48,513,516,66,66,516,516,48,48,513,579,579,579,44050,44050,44050,23482,513,66,66,66,44050,31078,44050,26943,324,570,576,579,576,570,576,210,675,678,684,201,684,678,684,210,675,570,684,579,684,570,684,156,675,147,684,147,684,156,684,156,675,678,576,579,576,678,576,210,675,678,147,147,678,678,210,210,675,579,579,579,44050,44050,44050,23482,675,147,147,147,44050,31078,44050,26943,324,651,576,660,576,651,576,48,675,516,684,39,684,516,684,48,675,651,684,660,684,651,684,75,675,66,684,66,684,75,684,75,675,516,576,660,576,516,576,48,675,516,66,66,516,516,48,48,675,660,660,660,44050,44050,44050,23482,675,66,66,66,44050,31078,44050,26943,324,651,576,660,576,651,576,210,675,678,684,201,684,678,684,210,675,651,684,660,684,651,684,36874,675,36051,684,36051,684,36051,684,36015,675,678,576,660,576,678,576,210,675,678,210,210,678,678,210,210,675,660,660,660,44050,44050,44050,23482,675,36051,34284,36051,44050,36051,44050,26943,324,570,657,660,657,570,657,48,675,678,522,39,522,678,522,48,675,570,522,660,522,570,522,75,675,66,522,66,522,75,522,75,675,678,657,660,657,678,657,48,675,678,66,66,678,678,48,48,675,660,660,660,44050,44050,44050,23482,675,66,66,66,44050,31078,44050,26943,324,570,657,660,657,570,657,156,675,678,684,201,684,678,684,156,675,570,684,660,684,570,684,156,675,156,684,156,684,156,684,156,675,678,657,660,657,678,657,36839,675,678,36273,36273,678,678,36273,22191,675,660,660,660,44050,44050,44050,23482,675,35544,36273,29787,44050,31078,36273,26943,324,651,657,660,657,651,657,48,675,678,684,39,684,678,684,48,675,651,684,660,684,651,684,75,675,66,684,66,684,75,684,75,675,678,657,660,657,678,657,48,675,678,66,66,678,678,48,48,675,660,660,660,36274,36274,36274,22186,675,66,66,66,36274,29782,36274,26943,324,651,657,660,657,651,657,34719,675,678,684,201,684,678,684,34719,675,651,684,660,684,651,684,34719,675,36051,684,36051,684,36051,684,34719,675,678,657,660,657,678,657,34719,675,678,36273,36303,678,678,36273,34719,675,660,660,660,36274,36298,36274,34719,675,36051,36273,36051,36274,36051,36273,26943,243,489,495,498,495,489,495,42495,513,516,522,525,522,516,522,42495,513,489,522,498,522,489,522,42495,513,43827,522,43827,522,43827,522,42495,513,516,495,498,495,516,495,42495,513,516,44049,44115,516,516,44049,42495,513,498,498,498,44050,44110,44050,42495,513,43827,44049,43827,44050,43827,44049,26943,324,570,576,579,576,570,576,42495,594,597,603,606,603,597,603,42495,594,570,603,579,603,570,603,42495,594,43827,603,43827,603,43827,603,42495,594,597,576,579,576,597,576,42495,594,597,44049,44115,597,597,44049,42495,594,579,579,579,44050,44110,44050,42495,594,43827,44049,43827,44050,43827,44049,26943,324,489,576,498,576,489,576,42495,594,516,603,525,603,516,603,42495,594,489,603,498,603,489,603,42495,594,43827,603,43827,603,43827,603,42495,594,516,576,498,576,516,576,42495,594,516,44049,44115,516,516,44049,42495,594,498,498,498,44050,44110,44050,42495,594,43827,44049,43827,44050,43827,44049,26943,324,651,576,660,576,651,576,42495,594,678,603,687,603,678,603,42495,594,651,603,660,603,651,603,42495,594,43827,603,43827,603,43827,603,42495,594,678,576,660,576,678,576,42495,594,678,44049,44115,678,678,44049,42495,594,660,660,660,44050,44110,44050,42495,594,43827,44049,43827,44050,43827,44049,26943,324,570,495,498,495,570,495,42495,594,597,522,525,522,597,522,42495,594,570,522,498,522,570,522,42495,594,43827,522,43827,522,43827,522,42495,594,597,495,498,495,597,495,42495,594,597,44049,44115,597,597,44049,42495,594,498,498,498,44050,44110,44050,42495,594,43827,44049,43827,44050,43827,44049,26943,324,570,657,660,657,570,657,42495,594,597,684,687,684,597,684,42495,594,570,684,660,684,570,684,42495,594,43827,684,43827,684,43827,684,42495,594,597,657,660,657,597,657,42495,594,597,44049,44115,597,597,44049,42495,594,660,660,660,44050,44110,44050,42495,594,43827,44049,43827,44050,43827,44049,26943,324,651,657,498,657,651,657,42495,594,678,684,525,684,678,684,42495,594,651,684,498,684,651,684,42495,594,43827,684,43827,684,43827,684,42495,594,678,657,498,657,678,657,42495,594,678,44049,44115,678,678,44049,42495,594,498,498,498,44050,44110,44050,42495,594,43827,44049,43827,44050,43827,44049,26943,324,651,657,660,657,651,657,34719,594,678,684,687,684,678,684,34719,594,651,684,660,684,651,684,34719,594,43827,684,43827,684,43827,684,34719,594,678,657,660,657,678,657,34719,594,678,44049,44079,678,678,44049,34719,594,660,660,660,44050,44074,44050,34719,594,43827,44049,43827,44050,43827,44049,26943,324,570,576,579,576,570,576,42495,513,516,522,525,522,516,522,42495,513,570,522,579,522,570,522,42495,513,43827,522,43827,522,43827,522,42495,513,516,576,579,576,516,576,42495,513,516,44049,44115,516,516,44049,42495,513,579,579,579,44050,44110,44050,42495,513,43827,44049,43827,44050,43827,44049,26943,324,570,576,579,576,570,576,42495,675,678,684,687,684,678,684,42495,675,570,684,579,684,570,684,42495,675,43827,684,43827,684,43827,684,42495,675,678,576,579,576,678,576,42495,675,678,44049,44115,678,678,44049,42495,675,579,579,579,44050,44110,44050,42495,675,43827,44049,43827,44050,43827,44049,26943,324,651,576,660,576,651,576,42495,675,516,684,525,684,516,684,42495,675,651,684,660,684,651,684,42495,675,43827,684,43827,684,43827,684,42495,675,516,576,660,576,516,576,42495,675,516,44049,44115,516,516,44049,42495,675,660,660,660,44050,44110,44050,42495,675,43827,44049,43827,44050,43827,44049,26943,324,651,576,660,576,651,576,42495,675,678,684,687,684,678,684,42495,675,651,684,660,684,651,684,42495,675,36051,684,36051,684,36051,684,42495,675,678,576,660,576,678,576,42495,675,678,44049,42999,678,678,44049,42495,675,660,660,660,44050,42994,44050,42495,675,36051,44049,36051,44050,36051,44049,26943,324,570,657,660,657,570,657,42495,675,678,522,525,522,678,522,42495,675,570,522,660,522,570,522,42495,675,43827,522,43827,522,43827,522,42495,675,678,657,660,657,678,657,42495,675,678,44049,44115,678,678,44049,42495,675,660,660,660,44050,44110,44050,42495,675,43827,44049,43827,44050,43827,44049,26943,324,570,657,660,657,570,657,42495,675,678,684,687,684,678,684,42495,675,570,684,660,684,570,684,42495,675,43827,684,43827,684,43827,684,42495,675,678,657,660,657,678,657,42495,675,678,36273,44115,678,678,36273,42495,675,660,660,660,44050,44110,44050,42495,675,43827,36273,43827,44050,43827,36273,26943,324,651,657,660,657,651,657,42495,675,678,684,525,684,678,684,42495,675,651,684,660,684,651,684,42495,675,43827,684,43827,684,43827,684,42495,675,678,657,660,657,678,657,42495,675,678,44049,44115,678,678,44049,42495,675,660,660,660,36274,44110,36274,42495,675,43827,44049,43827,36274,43827,44049,26943,324,651,657,660,657,651,657,34719,675,678,684,687,684,678,684,34719,675,651,684,660,684,651,684,34719,675,36051,684,36051,684,36051,684,34719,675,678,657,660,657,678,657,34719,675,678,36273,36303,678,678,36273,34719,675,660,660,660,36274,36298,36274,34719,675,36051,36273,36051,36274,36051,36273,26943]

theorem t6_7_len : t6_7.length = 2048 := by decide +kernel

theorem t6_7_ok : checkFrom 6 14336 t6_7 = true := by decide +kernel

def t6_8 : List Nat :=
  [243,246,252,255,252,246,252,264,270,273,279,282,279,273,279,291,270,246,279,255,279,246,279,264,270,300,279,309,279,300,279,318,270,273,252,255,252,273,252,264,270,273,306,309,306,273,306,291,270,300,306,255,306,300,306,264,270,300,306,309,306,300,306,26943,81,84,90,93,90,84,90,102,108,111,117,120,117,111,117,129,108,84,117,93,117,84,117,102,108,138,117,147,117,138,117,156,108,111,90,93,90,111,90,102,108,111,144,147,144,111,144,129,108,138,144,93,144,138,144,102,108,138,144,147,144,138,144,26943,81,246,90,255,90,246,90,264,108,273,117,282,117,273,117,291,108,246,117,255,117,246,117,264,108,300,117,309,117,300,117,318,108,273,90,255,90,273,90,264,108,273,144,309,144,273,144,291,108,300,144,255,144,300,144,264,108,300,144,309,144,300,144,26943,81,165,90,174,90,165,90,183,108,192,117,201,117,192,117,210,108,165,117,174,117,165,117,183,108,219,117,228,117,219,117,237,108,192,90,174,90,192,90,183,108,192,144,228,144,192,144,210,108,219,144,174,144,219,144,183,108,219,144,228,144,219,144,26943,81,84,252,255,252,84,252,264,108,111,279,282,279,111,279,291,108,84,279,255,279,84,279,264,108,138,279,309,279,138,279,318,108,111,252,255,252,111,252,264,108,111,306,309,306,111,306,291,108,138,306,255,306,138,306,264,108,138,306,309,306,138,306,26943,81,84,171,174,171,84,171,102,108,111,198,201,198,111,198,129,108,84,198,174,198,84,198,102,108,138,198,228,198,138,198,156,108,111,171,174,171,111,171,102,108,111,225,228,225,111,225,129,108,138,225,174,225,138,225,102,108,138,225,228,225,138,225,26943,81,165,171,255,171,165,171,264,108,192,198,282,198,192,198,291,108,165,198,255,198,165,198,264,108,219,198,309,198,219,198,318,108,192,171,255,171,192,171,264,108,192,225,309,225,192,225,291,108,219,225,255,225,219,225,264,108,219,225,309,225,219,225,26943,81,165,171,174,171,165,171,34719,108,192,198,201,198,192,198,34719,108,165,198,174,198,165,198,34719,108,219,198,228,198,219,198,34719,108,192,171,174,171,192,171,34719,108,192,225,228,225,192,225,34719,108,219,225,174,225,219,225,34719,108,219,225,228,225,219,225,26943,81,84,90,93,90,84,90,102,270,273,279,282,279,273,279,291,270,84,279,93,279,84,279,102,270,300,279,309,279,300,279,318,270,273,90,93,90,273,90,102,270,273,306,309,306,273,306,291,270,300,306,93,306,300,306,102,270,300,306,309,306,300,306,26943,81,84,90,93,90,84,90,102,189,192,198,201,198,192,198,210,189,84,198,93,198,84,198,102,189,138,198,147,198,138,198,156,189,192,90,93,90,192,90,102,189,192,144,147,144,192,144,210,189,138,144,93,144,138,144,102,189,138,144,147,144,138,144,26943,81,165,90,174,90,165,90,183,189,273,198,282,198,273,198,291,189,165,198,174,198,165,198,183,189,300,198,309,198,300,198,318,189,273,90,174,90,273,90,183,189,273,144,309,144,273,144,291,189,300,144,174,144,300,144,183,189,300,144,309,144,300,144,26943,81,165,90,174,90,165,90,183,189,192,198,201,198,192,198,210,189,165,198,174,198,165,198,183,189,36051,198,36051,198,36051,198,36015,189,192,90,174,90,192,90,183,189,192,144,210,144,192,144,210,189,174,144,174,144,183,144,183,189,36051,144,36051,144,36051,144,26943,81,84,171,174,171,84,171,102,189,192,279,282,279,192,279,291,189,84,279,174,279,84,279,102,189,138,279,309,279,138,279,318,189,192,171,174,171,192,171,102,189,192,306,309,306,192,306,291,189,138,306,174,306,138,306,102,189,138,306,309,306,138,306,26943,81,84,171,174,171,84,171,102,189,192,198,201,198,192,198,156,189,84,198,174,198,84,198,102,189,138,198,156,198,138,198,156,189,192,171,174,171,192,171,102,189,192,36273,36273,192,192,36273,22191,189,138,174,174,138,138,102,102,189,138,36273,29787,138,138,36273,26943,81,165,171,174,171,165,171,291,189,192,198,282,198,192,198,291,189,165,198,174,198,165,198,318,189,309,198,309,198,318,198,318,189,192,171,174,171,192,171,291,189,192,309,309,192,192,291,291,189,174,174,174,36274,36274,36274,22186,189,309,309,309,36274,29782,36274,26943,81,165,171,174,171,165,171,34719,189,192,198,201,198,192,198,34719,189,165,198,174,198,165,198,34719,189,36051,198,36051,198,36051,198,34719,189,192,171,174,171,192,171,34719,189,192,36273,36303,192,192,36273,34719,189,174,174,174,36274,36298,36274,34719,189,36051,36273,36051,36274,36051,36273,26943,243,246,252,255,252,246,252,264,270,273,279,282,279,273,279,291,270,246,279,255,279,246,279,264,270,300,279,309,279,300,279,318,270,273,252,255,252,273,252,264,270,273,306,309,306,273,306,291,270,300,306,255,306,300,306,264,270,300,306,309,306,300,306,26943,567,570,576,579,576,570,576,588,594,597,603,606,603,597,603,615,594,570,603,579,603,570,603,588,594,624,603,633,603,624,603,642,594,597,576,579,576,597,576,588,594,597,630,633,630,597,630,615,594,624,630,579,630,624,630,588,594,624,630,633,630,624,630,26943,567,246,576,255,576,246,576,264,594,273,603,282,603,273,603,291,594,246,603,255,603,246,603,264,594,300,603,309,603,300,603,318,594,273,576,255,576,273,576,264,594,273,630,309,630,273,630,291,594,300,630,255,630,300,630,264,594,300,630,309,630,300,630,26943,567,408,576,417,576,408,576,426,594,435,603,444,603,435,603,453,594,408,603,417,603,408,603,426,594,462,603,471,603,462,603,480,594,435,576,417,576,435,576,426,594,435,630,471,630,435,630,453,594,462,630,417,630,462,630,426,594,462,630,471,630,462,630,26943,567,570,252,255,252,570,252,264,594,597,279,282,279,597,279,291,594,570,279,255,279,570,279,264,594,624,279,309,279,624,279,318,594,597,252,255,252,597,252,264,594,597,306,309,306,597,306,291,594,624,306,255,306,624,306,264,594,624,306,309,306,624,306,26943,567,570,414,417,414,570,414,588,594,597,441,444,441,597,441,615,594,570,441,417,441,570,441,588,594,624,441,471,441,624,441,642,594,597,414,417,414,597,414,588,594,597,468,471,468,597,468,615,594,624,468,417,468,624,468,588,594,624,468,471,468,624,468,26943,567,408,414,255,414,408,414,264,594,435,441,282,441,435,441,291,594,408,441,255,441,408,441,264,594,462,441,309,441,462,441,318,594,435,414,255,414,435,414,264,594,435,468,309,468,435,468,291,594,462,468,255,468,462,468,264,594,462,468,309,468,462,468,26943,567,408,414,417,414,408,414,34719,594,435,441,444,441,435,441,34719,594,408,441,417,441,408,441,34719,594,462,441,471,441,462,441,34719,594,435,414,417,414,435,414,34719,594,435,468,471,468,435,468,34719,594,462,468,417,468,462,468,34719,594,462,468,471,468,462,468,26943,567,570,576,579,576,570,576,588,270,273,279,282,279,273,279,291,270,570,279,579,279,570,279,588,270,300,279,309,279,300,279,318,270,273,576,579,576,273,576,588,270,273,306,309,306,273,306,291,270,300,306,579,306,300,306,588,270,300,306,309,306,300,306,26943,567,570,576,579,576,570,576,588,432,435,441,444,441,435,441,453,432,570,441,579,441,570,441,588,432,624,441,633,441,624,441,642,432,435,576,579,576,435,576,588,432,435,630,633,630,435,630,453,432,624,630,579,630,624,630,588,432,624,630,633,630,624,630,26943,567,408,576,417,576,408,576,426,432,273,441,282,441,273,441,291,432,408,441,417,441,408,441,426,432,300,441,309,441,300,441,318,432,273,576,417,576,273,576,426,432,273,630,309,630,273,630,291,432,300,630,417,630,300,630,426,432,300,630,309,630,300,630,26943,567,408,576,417,576,408,576,426,432,435,441,444,441,435,441,453,432,408,441,417,441,408,441,426,432,36051,441,36051,441,36051,441,36015,432,435,576,417,576,435,576,426,432,435,630,453,630,435,630,453,432,417,630,417,630,426,630,426,432,36051,630,36051,630,36051,630,26943,567,570,414,417,414,570,414,588,432,435,279,282,279,435,279,291,432,570,279,417,279,570,279,588,432,624,279,309,279,624,279,318,432,435,414,417,414,435,414,588,432,435,306,309,306,435,306,291,432,624,306,417,306,624,306,588,432,624,306,309,306,624,306,26943,567,570,414,417,414,570,414,588,432,435,441,444,441,435,441,642,432,570,441,417,441,570,441,588,432,624,441,642,441,624,441,642,432,435,414,417,414,435,414,588,432,435,36273,36273,435,435,36273,22191,432,624,417,417,624,624,588,588,432,624,36273,29787,624,624,36273,26943,567,408,414,417,414,408,414,291,432,435,441,282,441,435,441,291,432,408,441,417,441,408,441,318,432,309,441,309,441,318,441,318,432,435,414,417,414,435,414,291,432,435,309,309,435,435,291,291,432,417,417,417,36274,36274,36274,22186,432,309,309,309,36274,29782,36274,26943,567,408,414,417,414,408,414,34719,432,435,441,444,441,435,441,34719,432,408,441,417,441,408,441,34719,432,36051,441,36051,441,36051,441,34719,432,435,414,417,414,435,414,34719,432,435,36273,36303,435,435,36273,34719,432,417,417,417,36274,36298,36274,34719,432,36051,36273,36051,36274,36051,36273,26943]

theorem t6_8_len : t6_8.length = 2048 := by decide +kernel

theorem t6_8_ok : checkFrom 6 16384 t6_8 = true := by decide +kernel

def t6_9 : List Nat :=
  [243,489,252,498,252,489,252,507,270,516,279,525,279,516,279,534,270,489,279,498,279,489,279,507,270,543,279,552,279,543,279,561,270,516,252,498,252,516,252,507,270,516,306,552,306,516,306,534,270,543,306,498,306,543,306,507,270,543,306,552,306,543,306,26943,567,84,576,93,576,84,576,102,594,111,603,120,603,111,603,129,594,84,603,93,603,84,603,102,594,138,603,147,603,138,603,156,594,111,576,93,576,111,576,102,594,111,630,147,630,111,630,129,594,138,630,93,630,138,630,102,594,138,630,147,630,138,630,26943,567,489,576,498,576,489,576,507,594,516,603,525,603,516,603,534,594,489,603,498,603,489,603,507,594,543,603,552,603,543,603,561,594,516,576,498,576,516,576,507,594,516,630,552,630,516,630,534,594,543,630,498,630,543,630,507,594,543,630,552,630,543,630,26943,567,165,576,174,576,165,576,183,594,192,603,201,603,192,603,210,594,165,603,174,603,165,603,183,594,219,603,228,603,219,603,237,594,192,576,174,576,192,576,183,594,192,630,228,630,192,630,210,594,219,630,174,630,219,630,183,594,219,630,228,630,219,630,26943,567,84,252,498,252,84,252,507,594,111,279,525,279,111,279,534,594,84,279,498,279,84,279,507,594,138,279,552,279,138,279,561,594,111,252,498,252,111,252,507,594,111,306,552,306,111,306,534,594,138,306,498,306,138,306,507,594,138,306,552,306,138,306,26943,567,84,414,174,414,84,414,102,594,111,441,201,441,111,441,129,594,84,441,174,441,84,441,102,594,138,441,228,441,138,441,156,594,111,414,174,414,111,414,102,594,111,468,228,468,111,468,129,594,138,468,174,468,138,468,102,594,138,468,228,468,138,468,26943,567,165,414,498,414,165,414,507,594,192,441,525,441,192,441,534,594,165,441,498,441,165,441,507,594,219,441,552,441,219,441,561,594,192,414,498,414,192,414,507,594,192,468,552,468,192,468,534,594,219,468,498,468,219,468,507,594,219,468,552,468,219,468,26943,567,165,414,174,414,165,414,34719,594,192,441,201,441,192,441,34719,594,165,441,174,441,165,441,34719,594,219,441,228,441,219,441,34719,594,192,414,174,414,192,414,34719,594,192,468,228,468,192,468,34719,594,219,468,174,468,219,468,34719,594,219,468,228,468,219,468,26943,567,84,576,93,576,84,576,102,270,516,279,525,279,516,279,534,270,84,279,93,279,84,279,102,270,543,279,552,279,543,279,561,270,516,576,93,576,516,576,102,270,516,306,552,306,516,306,534,270,543,306,93,306,543,306,102,270,543,306,552,306,543,306,26943,567,84,576,93,576,84,576,102,432,192,441,201,441,192,441,210,432,84,441,93,441,84,441,102,432,138,441,147,441,138,441,156,432,192,576,93,576,192,576,102,432,192,630,147,630,192,630,210,432,138,630,93,630,138,630,102,432,138,630,147,630,138,630,26943,567,165,576,174,576,165,576,183,432,516,441,525,441,516,441,534,432,165,441,174,441,165,441,183,432,543,441,552,441,543,441,561,432,516,576,174,576,516,576,183,432,516,630,552,630,516,630,534,432,543,630,174,630,543,630,183,432,543,630,552,630,543,630,26943,567,165,576,174,576,165,576,183,432,192,441,201,441,192,441,210,432,165,441,174,441,165,441,183,432,36051,441,36051,441,36051,441,36015,432,192,576,174,576,192,576,183,432,192,630,210,630,192,630,210,432,174,630,174,630,183,630,183,432,36051,630,36051,630,36051,630,26943,567,84,414,174,414,84,414,102,432,192,279,525,279,192,279,534,432,84,279,174,279,84,279,102,432,138,279,552,279,138,279,561,432,192,414,174,414,192,414,102,432,192,306,552,306,192,306,534,432,138,306,174,306,138,306,102,432,138,306,552,306,138,306,26943,567,84,414,174,414,84,414,102,432,192,441,201,441,192,441,156,432,84,441,174,441,84,441,102,432,138,441,156,441,138,441,156,432,192,414,174,414,192,414,102,432,192,36273,36273,192,192,36273,22191,432,138,174,174,138,138,102,102,432,138,36273,29787,138,138,36273,26943,567,165,414,174,414,165,414,534,432,192,441,525,441,192,441,534,432,165,441,174,441,165,441,561,432,552,441,552,441,561,441,561,432,192,414,174,414,192,414,534,432,192,552,552,192,192,534,534,432,174,174,174,36274,36274,36274,22186,432,552,552,552,36274,29782,36274,26943,567,165,414,174,414,165,414,34719,432,192,441,201,441,192,441,34719,432,165,441,174,441,165,441,34719,432,36051,441,36051,441,36051,441,34719,432,192,414,174,414,192,414,34719,432,192,36273,36303,192,192,36273,34719,432,174,174,174,36274,36298,36274,34719,432,36051,36273,36051,36274,36051,36273,26943,243,489,252,498,252,489,252,507,270,516,279,525,279,516,279,534,270,489,279,498,279,489,279,507,270,543,279,552,279,543,279,561,270,516,252,498,252,516,252,507,270,516,306,552,306,516,306,534,270,543,306,498,306,543,306,507,270,543,306,552,306,543,306,26943,567,570,576,579,576,570,576,588,594,597,603,606,603,597,603,615,594,570,603,579,603,570,603,588,594,624,603,633,603,624,603,642,594,597,576,579,576,597,576,588,594,597,630,633,630,597,630,615,594,624,630,579,630,624,630,588,594,624,630,633,630,624,630,26943,567,489,576,498,576,489,576,507,594,516,603,525,603,516,603,534,594,489,603,498,603,489,603,507,594,543,603,552,603,543,603,561,594,516,576,498,576,516,576,507,594,516,630,552,630,516,630,534,594,543,630,498,630,543,630,507,594,543,630,552,630,543,630,26943,567,45159,576,45159,576,45159,576,45087,594,45159,603,45159,603,45159,603,45087,594,45159,603,45159,603,45159,603,45087,594,45123,603,45123,603,45123,603,45087,594,45159,576,45159,576,45159,576,45087,594,45159,630,45159,630,45159,630,45087,594,45159,630,45159,630,45159,630,45087,594,45123,630,45123,630,45123,630,26943,567,570,252,498,252,570,252,507,594,597,279,525,279,597,279,534,594,570,279,498,279,570,279,507,594,624,279,552,279,624,279,561,594,597,252,498,252,597,252,507,594,597,306,552,306,597,306,534,594,624,306,498,306,624,306,507,594,624,306,552,306,624,306,26943,567,570,414,588,414,570,414,588,594,597,441,615,441,597,441,615,594,570,441,588,441,570,441,588,594,624,441,642,441,624,441,642,594,597,414,588,414,597,414,588,594,597,468,615,468,597,468,615,594,624,468,588,468,624,468,588,594,624,468,45339,468,624,468,26943,567,498,414,498,414,507,414,507,594,525,441,525,441,534,441,534,594,498,441,498,441,507,441,507,594,552,441,552,441,561,441,561,594,498,414,498,414,507,414,507,594,552,468,552,468,534,468,534,594,498,468,498,468,507,468,507,594,552,468,552,468,45334,468,26943,567,45159,414,45159,414,45159,414,34719,594,45159,441,45159,441,45159,441,34719,594,45159,441,45159,441,45159,441,34719,594,45123,441,45123,441,45123,441,34719,594,45159,414,45159,414,45159,414,34719,594,45159,468,45159,468,45159,468,34719,594,45159,468,45159,468,45159,468,34719,594,45123,468,45123,468,45123,468,26943,567,570,576,579,576,570,576,588,270,516,279,525,279,516,279,534,270,570,279,579,279,570,279,588,270,543,279,552,279,543,279,561,270,516,576,579,576,516,576,588,270,516,306,552,306,516,306,534,270,543,306,579,306,543,306,588,270,543,306,552,306,543,306,26943,567,570,576,579,576,570,576,588,432,624,441,633,441,624,441,642,432,570,441,579,441,570,441,588,432,624,441,633,441,624,441,642,432,624,576,579,576,624,576,588,432,624,630,633,630,624,630,45519,432,624,630,579,630,624,630,588,432,624,630,633,630,624,630,26943,567,516,576,525,576,516,576,534,432,516,441,525,441,516,441,534,432,543,441,552,441,543,441,561,432,543,441,552,441,543,441,561,432,516,576,552,576,516,576,534,432,516,630,552,630,516,630,534,432,543,630,552,630,543,630,45514,432,543,630,552,630,543,630,26943,567,45159,576,45159,576,45159,576,45087,432,45159,441,45159,441,45159,441,45087,432,45159,441,45159,441,45159,441,45087,432,36051,441,36051,441,36051,441,36015,432,45159,576,45159,576,45159,576,45087,432,45159,630,45159,630,45159,630,45087,432,45159,630,45159,630,45159,630,45087,432,36051,630,36051,630,36051,630,26943,567,570,414,525,414,570,414,588,432,624,279,525,279,624,279,534,432,570,279,552,279,570,279,588,432,624,279,552,279,624,279,561,432,624,414,552,414,624,414,588,432,624,306,552,306,624,306,534,432,624,306,552,306,624,306,588,432,624,306,552,306,624,306,26943,567,570,414,588,414,570,414,588,432,624,441,642,441,624,441,642,432,570,441,588,441,570,441,588,432,624,441,642,441,624,441,642,432,624,414,588,414,624,414,588,432,624,36273,36273,624,624,36273,22191,432,624,588,588,624,624,588,588,432,624,36273,29787,624,624,36273,26943,567,525,414,525,414,534,414,534,432,525,441,525,441,534,441,534,432,552,441,552,441,561,441,561,432,552,441,552,441,561,441,561,432,552,414,552,414,534,414,534,432,552,552,552,534,534,534,534,432,552,552,552,36274,36274,36274,22186,432,552,552,552,36274,29782,36274,26943,567,45159,414,45159,414,45159,414,34719,432,45159,441,45159,441,45159,441,34719,432,45159,441,45159,441,45159,441,34719,432,36051,441,36051,441,36051,441,34719,432,45159,414,45159,414,45159,414,34719,432,45159,36273,45159,41449,45159,36273,34719,432,45159,41629,45159,36274,45159,36274,34719,432,36051,36273,36051,36274,36051,36273,26943]

theorem t6_9_len : t6_9.length = 2048 := by decide +kernel

theorem t6_9_ok : checkFrom 6 18432 t6_9 = true := by decide +kernel

def t6_10 : List Nat :=
  [243,246,495,498,495,246,495,264,270,273,522,525,522,273,522,291,270,246,522,498,522,246,522,264,270,300,522,552,522,300,522,318,270,273,495,498,495,273,495,264,270,273,549,552,549,273,549,291,270,300,549,498,549,300,549,264,270,300,549,552,549,300,549,26943,567,570,90,93,90,570,90,102,594,597,117,120,117,597,117,129,594,570,117,93,117,570,117,102,594,624,117,147,117,624,117,156,594,597,90,93,90,597,90,102,594,597,144,147,144,597,144,129,594,624,144,93,144,624,144,102,594,624,144,147,144,624,144,26943,567,246,90,498,90,246,90,264,594,273,117,525,117,273,117,291,594,246,117,498,117,246,117,264,594,300,117,552,117,300,117,318,594,273,90,498,90,273,90,264,594,273,144,552,144,273,144,291,594,300,144,498,144,300,144,264,594,300,144,552,144,300,144,26943,567,408,90,174,90,408,90,183,594,435,117,201,117,435,117,210,594,408,117,174,117,408,117,183,594,462,117,228,117,462,117,237,594,435,90,174,90,435,90,183,594,435,144,228,144,435,144,210,594,462,144,174,144,462,144,183,594,462,144,228,144,462,144,26943,567,570,495,498,495,570,495,264,594,597,522,525,522,597,522,291,594,570,522,498,522,570,522,264,594,624,522,552,522,624,522,318,594,597,495,498,495,597,495,264,594,597,549,552,549,597,549,291,594,624,549,498,549,624,549,264,594,624,549,552,549,624,549,26943,567,570,171,174,171,570,171,102,594,597,198,201,198,597,198,129,594,570,198,174,198,570,198,102,594,624,198,228,198,624,198,156,594,597,171,174,171,597,171,102,594,597,225,228,225,597,225,129,594,624,225,174,225,624,225,102,594,624,225,228,225,624,225,26943,567,408,171,498,171,408,171,264,594,435,198,525,198,435,198,291,594,408,198,498,198,408,198,264,594,462,198,552,198,462,198,318,594,435,171,498,171,435,171,264,594,435,225,552,225,435,225,291,594,462,225,498,225,462,225,264,594,462,225,552,225,462,225,26943,567,408,171,174,171,408,171,34719,594,435,198,201,198,435,198,34719,594,408,198,174,198,408,198,34719,594,462,198,228,198,462,198,34719,594,435,171,174,171,435,171,34719,594,435,225,228,225,435,225,34719,594,462,225,174,225,462,225,34719,594,462,225,228,225,462,225,26943,567,570,90,93,90,570,90,102,270,273,522,525,522,273,522,291,270,570,522,93,522,570,522,102,270,300,522,552,522,300,522,318,270,273,90,93,90,273,90,102,270,273,549,552,549,273,549,291,270,300,549,93,549,300,549,102,270,300,549,552,549,300,549,26943,567,570,90,93,90,570,90,102,432,435,198,201,198,435,198,210,432,570,198,93,198,570,198,102,432,624,198,147,198,624,198,156,432,435,90,93,90,435,90,102,432,435,144,147,144,435,144,210,432,624,144,93,144,624,144,102,432,624,144,147,144,624,144,26943,567,408,90,174,90,408,90,183,432,273,198,525,198,273,198,291,432,408,198,174,198,408,198,183,432,300,198,552,198,300,198,318,432,273,90,174,90,273,90,183,432,273,144,552,144,273,144,291,432,300,144,174,144,300,144,183,432,300,144,552,144,300,144,26943,567,408,90,174,90,408,90,183,432,435,198,201,198,435,198,210,432,408,198,174,198,408,198,183,432,36051,198,36051,198,36051,198,36015,432,435,90,174,90,435,90,183,432,435,144,210,144,435,144,210,432,174,144,174,144,183,144,183,432,36051,144,36051,144,36051,144,26943,567,570,171,174,171,570,171,102,432,435,522,525,522,435,522,291,432,570,522,174,522,570,522,102,432,624,522,552,522,624,522,318,432,435,171,174,171,435,171,102,432,435,549,552,549,435,549,291,432,624,549,174,549,624,549,102,432,624,549,552,549,624,549,26943,567,570,171,174,171,570,171,102,432,435,198,201,198,435,198,156,432,570,198,174,198,570,198,102,432,624,198,156,198,624,198,156,432,435,171,174,171,435,171,102,432,435,36273,36273,435,435,36273,22191,432,624,174,174,624,624,102,102,432,624,36273,29787,624,624,36273,26943,567,408,171,174,171,408,171,291,432,435,198,525,198,435,198,291,432,408,198,174,198,408,198,318,432,552,198,552,198,318,198,318,432,435,171,174,171,435,171,291,432,435,552,552,435,435,291,291,432,174,174,174,36274,36274,36274,22186,432,552,552,552,36274,29782,36274,26943,567,408,171,174,171,408,171,34719,432,435,198,201,198,435,198,34719,432,408,198,174,198,408,198,34719,432,36051,198,36051,198,36051,198,34719,432,435,171,174,171,435,171,34719,432,435,36273,36303,435,435,36273,34719,432,174,174,174,36274,36298,36274,34719,432,36051,36273,36051,36274,36051,36273,26943,243,246,495,498,495,246,495,264,270,273,522,525,522,273,522,291,270,246,522,498,522,246,522,264,270,300,522,552,522,300,522,318,270,273,495,498,495,273,495,264,270,273,549,552,549,273,549,291,270,300,549,498,549,300,549,264,270,300,549,552,549,300,549,26943,567,570,576,579,576,570,576,426,594,597,603,606,603,597,603,453,594,570,603,579,603,570,603,426,594,624,603,633,603,624,603,480,594,597,576,579,576,597,576,426,594,597,630,633,630,597,630,453,594,624,630,579,630,624,630,426,594,624,630,633,630,624,630,26943,567,246,576,498,576,246,576,264,594,273,603,525,603,273,603,291,594,246,603,498,603,246,603,264,594,300,603,552,603,300,603,318,594,273,576,498,576,273,576,264,594,273,630,552,630,273,630,291,594,300,630,498,630,300,630,264,594,300,630,552,630,300,630,26943,567,408,576,426,576,408,576,426,594,435,603,453,603,435,603,453,594,408,603,426,603,408,603,426,594,462,603,480,603,462,603,480,594,435,576,426,576,435,576,426,594,435,630,453,630,435,630,453,594,462,630,426,630,462,630,426,594,462,630,38859,630,462,630,26943,567,570,495,498,495,570,495,264,594,597,522,525,522,597,522,291,594,570,522,498,522,570,522,264,594,624,522,552,522,624,522,318,594,597,495,498,495,597,495,264,594,597,549,552,549,597,549,291,594,624,549,498,549,624,549,264,594,624,549,552,549,624,549,26943,567,570,45381,45381,570,570,45381,23703,594,597,45381,45381,597,597,45381,23703,594,570,45381,45381,570,570,45381,23703,594,624,45381,45381,624,624,45381,23703,594,597,45381,45381,597,597,45381,23703,594,597,45345,45345,597,597,45345,23703,594,624,45381,45381,624,624,45381,23703,594,624,45345,45345,624,624,45345,26943,567,408,498,498,408,408,264,264,594,435,525,525,435,435,291,291,594,408,498,498,408,408,264,264,594,462,552,552,462,462,318,318,594,435,498,498,435,435,264,264,594,435,552,552,435,435,291,291,594,462,498,498,462,462,264,264,594,462,552,552,462,462,45119,26943,567,408,45381,38895,408,408,45381,34719,594,435,45381,38895,435,435,45381,34719,594,408,45381,38895,408,408,45381,34719,594,462,45381,38895,462,462,45381,34719,594,435,45381,38895,435,435,45381,34719,594,435,45345,38895,435,435,45345,34719,594,462,45381,38895,462,462,45381,34719,594,462,45345,38859,462,462,45345,26943,567,570,576,579,576,570,576,426,270,273,522,525,522,273,522,291,270,570,522,579,522,570,522,426,270,300,522,552,522,300,522,318,270,273,576,579,576,273,576,426,270,273,549,552,549,273,549,291,270,300,549,579,549,300,549,426,270,300,549,552,549,300,549,26943,567,570,576,579,576,570,576,426,432,435,630,633,630,435,630,453,432,570,630,579,630,570,630,426,432,624,630,633,630,624,630,30399,432,435,576,579,576,435,576,426,432,435,630,633,630,435,630,453,432,624,630,579,630,624,630,426,432,624,630,633,630,624,630,26943,567,408,576,525,576,408,576,426,432,273,630,525,630,273,630,291,432,408,630,552,630,408,630,426,432,300,630,552,630,300,630,318,432,273,576,552,576,273,576,426,432,273,630,552,630,273,630,291,432,300,630,552,630,300,630,426,432,300,630,552,630,300,630,26943,567,408,576,426,576,408,576,426,432,435,630,453,630,435,630,453,432,408,630,426,630,408,630,426,432,36051,630,36051,630,36051,630,36015,432,435,576,426,576,435,576,426,432,435,630,453,630,435,630,453,432,426,630,426,630,426,630,426,432,36051,630,36051,630,36051,630,26943,567,570,522,525,522,570,522,291,432,435,522,525,522,435,522,291,432,570,522,552,522,570,522,318,432,624,522,552,522,624,522,318,432,435,549,552,549,435,549,291,432,435,549,552,549,435,549,291,432,624,549,552,549,624,549,45479,432,624,549,552,549,624,549,26943,567,570,45381,45381,570,570,45381,23703,432,435,45381,45381,435,435,45381,23703,432,570,45381,45381,570,570,45381,23703,432,624,45381,45381,624,624,45381,23703,432,435,45381,45381,435,435,45381,23703,432,435,36273,36273,435,435,36273,22191,432,624,45381,45381,624,624,45381,23703,432,624,36273,29787,624,624,36273,26943,567,408,525,525,408,408,291,291,432,435,525,525,435,435,291,291,432,408,552,552,408,408,318,318,432,552,552,552,318,318,318,318,432,435,552,552,435,435,291,291,432,435,552,552,435,435,291,291,432,552,552,552,36274,36274,36274,22186,432,552,552,552,36274,29782,36274,26943,567,408,45381,38895,408,408,45381,34719,432,435,45381,38895,435,435,45381,34719,432,408,45381,38895,408,408,45381,34719,432,36051,45381,36051,42529,36051,45381,34719,432,435,45381,38895,435,435,45381,34719,432,435,36273,36303,435,435,36273,34719,432,42889,45381,38895,36274,36298,45381,34719,432,36051,36273,36051,36274,36051,36273,26943]

theorem t6_10_len : t6_10.length = 2048 := by decide +kernel

theorem t6_10_ok : checkFrom 6 20480 t6_10 = true := by decide +kernel

def t6_11 : List Nat :=
  [243,489,495,498,495,489,495,102,270,516,522,525,522,516,522,129,270,489,522,498,522,489,522,102,270,543,522,552,522,543,522,156,270,516,495,498,495,516,495,102,270,516,549,552,549,516,549,129,270,543,549,498,549,543,549,102,270,543,549,552,549,543,549,26943,567,570,576,93,576,570,576,102,594,597,603,120,603,597,603,129,594,570,603,93,603,570,603,102,594,624,603,147,603,624,603,156,594,597,576,93,576,597,576,102,594,597,630,147,630,597,630,129,594,624,630,93,630,624,630,102,594,624,630,147,630,624,630,26943,567,489,576,498,576,489,576,183,594,516,603,525,603,516,603,210,594,489,603,498,603,489,603,183,594,543,603,552,603,543,603,237,594,516,576,498,576,516,576,183,594,516,630,552,630,516,630,210,594,543,630,498,630,543,630,183,594,543,630,552,630,543,630,26943,567,174,576,174,576,183,576,183,594,201,603,201,603,210,603,210,594,174,603,174,603,183,603,183,594,228,603,228,603,237,603,237,594,174,576,174,576,183,576,183,594,228,630,228,630,210,630,210,594,174,630,174,630,183,630,183,594,228,630,228,630,38854,630,26943,567,570,495,498,495,570,495,102,594,597,522,525,522,597,522,129,594,570,522,498,522,570,522,102,594,624,522,552,522,624,522,156,594,597,495,498,495,597,495,102,594,597,549,552,549,597,549,129,594,624,549,498,549,624,549,102,594,624,549,552,549,624,549,26943,567,570,174,174,570,570,102,102,594,597,201,201,597,597,129,129,594,570,174,174,570,570,102,102,594,624,228,228,624,624,156,156,594,597,174,174,597,597,102,102,594,597,228,228,597,597,129,129,594,624,174,174,624,624,102,102,594,624,228,228,624,624,38639,26943,567,498,498,498,45382,45382,45382,23698,594,525,525,525,45382,45382,45382,23698,594,498,498,498,45382,45382,45382,23698,594,552,552,552,45382,45382,45382,23698,594,498,498,498,45382,45382,45382,23698,594,552,552,552,45382,45382,45382,23698,594,498,498,498,45346,45346,45346,23698,594,552,552,552,45346,45346,45346,26943,567,174,174,174,45382,38890,45382,34719,594,201,201,201,45382,38890,45382,34719,594,174,174,174,45382,38890,45382,34719,594,228,228,228,45382,38890,45382,34719,594,174,174,174,45382,38890,45382,34719,594,228,228,228,45382,38890,45382,34719,594,174,174,174,45346,38890,45346,34719,594,228,228,228,45346,38854,45346,26943,567,570,576,93,576,570,576,102,270,516,522,525,522,516,522,210,270,570,522,93,522,570,522,102,270,543,522,552,522,543,522,156,270,516,576,93,576,516,576,102,270,516,549,552,549,516,549,210,270,543,549,93,549,543,549,102,270,543,549,552,549,543,549,26943,567,570,576,93,576,570,576,102,432,624,630,201,630,624,630,210,432,570,630,93,630,570,630,102,432,624,630,147,630,624,630,156,432,624,576,93,576,624,576,102,432,624,630,147,630,624,630,210,432,624,630,93,630,624,630,102,432,624,630,147,630,624,630,26943,567,516,576,174,576,516,576,183,432,516,630,525,630,516,630,210,432,543,630,174,630,543,630,183,432,543,630,552,630,543,630,30394,432,516,576,174,576,516,576,183,432,516,630,552,630,516,630,210,432,543,630,174,630,543,630,183,432,543,630,552,630,543,630,26943,567,174,576,174,576,183,576,183,432,201,630,201,630,210,630,210,432,174,630,174,630,183,630,183,432,36051,630,36051,630,36051,630,36015,432,174,576,174,576,183,576,183,432,210,630,210,630,210,630,210,432,174,630,174,630,183,630,183,432,36051,630,36051,630,36051,630,26943,567,570,522,174,522,570,522,102,432,624,522,525,522,624,522,156,432,570,522,174,522,570,522,102,432,624,522,552,522,624,522,156,432,624,549,174,549,624,549,102,432,624,549,552,549,624,549,30359,432,624,549,174,549,624,549,102,432,624,549,552,549,624,549,26943,567,570,174,174,570,570,102,102,432,624,201,201,624,624,156,156,432,570,174,174,570,570,102,102,432,624,156,156,624,624,156,156,432,624,174,174,624,624,102,102,432,624,36273,36273,624,624,36273,22191,432,624,174,174,624,624,102,102,432,624,36273,29787,624,624,36273,26943,567,174,174,174,45382,45382,45382,23698,432,525,525,525,45382,45382,45382,23698,432,174,174,174,45382,45382,45382,23698,432,552,552,552,45382,45382,45382,23698,432,174,174,174,45382,45382,45382,23698,432,552,552,552,45382,45382,45382,23698,432,174,174,174,36274,36274,36274,22186,432,552,552,552,36274,29782,36274,26943,567,174,174,174,45382,38890,45382,34719,432,201,201,201,45382,38890,45382,34719,432,174,174,174,45382,38890,45382,34719,432,36051,26509,36051,45382,36051,45382,34719,432,174,174,174,45382,38890,45382,34719,432,27769,36273,36303,45382,38890,36273,34719,432,174,174,174,36274,36298,36274,34719,432,36051,36273,36051,36274,36051,36273,26943,243,489,495,498,495,489,495,42495,270,516,522,525,522,516,522,42495,270,489,522,498,522,489,522,42495,270,543,522,552,522,543,522,42495,270,516,495,498,495,516,495,42495,270,516,549,552,549,516,549,42495,270,543,549,498,549,543,549,42495,270,543,549,552,549,543,549,26943,567,570,576,579,576,570,576,42495,594,597,603,606,603,597,603,42495,594,570,603,579,603,570,603,42495,594,624,603,633,603,624,603,42495,594,597,576,579,576,597,576,42495,594,597,630,633,630,597,630,42495,594,624,630,579,630,624,630,42495,594,624,630,633,630,624,630,26943,567,489,576,498,576,489,576,42495,594,516,603,525,603,516,603,42495,594,489,603,498,603,489,603,42495,594,543,603,552,603,543,603,42495,594,516,576,498,576,516,576,42495,594,516,630,552,630,516,630,42495,594,543,630,498,630,543,630,42495,594,543,630,552,630,543,630,26943,567,45159,576,45159,576,45159,576,42495,594,45159,603,45159,603,45159,603,42495,594,45159,603,45159,603,45159,603,42495,594,45123,603,45123,603,45123,603,42495,594,45159,576,45159,576,45159,576,42495,594,45159,630,45159,630,45159,630,42495,594,45159,630,45159,630,45159,630,42495,594,45123,630,45123,630,45123,630,26943,567,570,495,498,495,570,495,42495,594,597,522,525,522,597,522,42495,594,570,522,498,522,570,522,42495,594,624,522,552,522,624,522,42495,594,597,495,498,495,597,495,42495,594,597,549,552,549,597,549,42495,594,624,549,498,549,624,549,42495,594,624,549,552,549,624,549,26943,567,570,45381,45411,570,570,45381,42495,594,597,45381,45411,597,597,45381,42495,594,570,45381,45411,570,570,45381,42495,594,624,45381,45411,624,624,45381,42495,594,597,45381,45411,597,597,45381,42495,594,597,45345,45411,597,597,45345,42495,594,624,45381,45411,624,624,45381,42495,594,624,45345,45339,624,624,45345,26943,567,498,498,498,45382,45406,45382,42495,594,525,525,525,45382,45406,45382,42495,594,498,498,498,45382,45406,45382,42495,594,552,552,552,45382,45406,45382,42495,594,498,498,498,45382,45406,45382,42495,594,552,552,552,45382,45406,45382,42495,594,498,498,498,45346,45406,45346,42495,594,552,552,552,45346,45334,45346,26943,567,45159,45381,45159,45382,45159,45381,34719,594,45159,45381,45159,45382,45159,45381,34719,594,45159,45381,45159,45382,45159,45381,34719,594,45123,45381,45123,45382,45123,45381,34719,594,45159,45381,45159,45382,45159,45381,34719,594,45159,45345,45159,45382,45159,45345,34719,594,45159,45381,45159,45346,45159,45381,34719,594,45123,45345,45123,45346,45123,45345,26943,567,570,576,579,576,570,576,42495,270,516,522,525,522,516,522,42495,270,570,522,579,522,570,522,42495,270,543,522,552,522,543,522,42495,270,516,576,579,576,516,576,42495,270,516,549,552,549,516,549,42495,270,543,549,579,549,543,549,42495,270,543,549,552,549,543,549,26943,567,570,576,579,576,570,576,42495,432,624,630,633,630,624,630,42495,432,570,630,579,630,570,630,42495,432,624,630,633,630,624,630,42495,432,624,576,579,576,624,576,42495,432,624,630,633,630,624,630,42495,432,624,630,579,630,624,630,42495,432,624,630,633,630,624,630,26943,567,516,576,525,576,516,576,42495,432,516,630,525,630,516,630,42495,432,543,630,552,630,543,630,42495,432,543,630,552,630,543,630,42495,432,516,576,552,576,516,576,42495,432,516,630,552,630,516,630,42495,432,543,630,552,630,543,630,42495,432,543,630,552,630,543,630,26943,567,45159,576,45159,576,45159,576,42495,432,45159,630,45159,630,45159,630,42495,432,45159,630,45159,630,45159,630,42495,432,36051,630,36051,630,36051,630,42495,432,45159,576,45159,576,45159,576,42495,432,45159,630,45159,630,45159,630,42495,432,45159,630,45159,630,45159,630,42495,432,36051,630,36051,630,36051,630,26943,567,570,522,525,522,570,522,42495,432,624,522,525,522,624,522,42495,432,570,522,552,522,570,522,42495,432,624,522,552,522,624,522,42495,432,624,549,552,549,624,549,42495,432,624,549,552,549,624,549,42495,432,624,549,552,549,624,549,42495,432,624,549,552,549,624,549,26943,567,570,45381,45411,570,570,45381,42495,432,624,45381,45411,624,624,45381,42495,432,570,45381,45411,570,570,45381,42495,432,624,45381,43179,624,624,45381,42495,432,624,45381,45411,624,624,45381,42495,432,624,36273,45411,624,624,36273,42495,432,624,45381,45411,624,624,45381,42495,432,624,36273,29787,624,624,36273,26943,567,525,525,525,45382,45406,45382,42495,432,525,525,525,45382,45406,45382,42495,432,552,552,552,45382,45406,45382,42495,432,552,552,552,45382,43174,45382,42495,432,552,552,552,45382,45406,45382,42495,432,552,552,552,45382,45406,45382,42495,432,552,552,552,36274,45406,36274,42495,432,552,552,552,36274,29782,36274,26943,567,45159,45381,45159,45382,45159,45381,34719,432,45159,45381,45159,45382,45159,45381,34719,432,45159,45381,45159,45382,45159,45381,34719,432,36051,45381,36051,45382,36051,45381,34719,432,45159,45381,45159,45382,45159,45381,34719,432,45159,36273,45159,45382,45159,36273,34719,432,45159,45381,45159,36274,45159,45381,34719,432,36051,36273,36051,36274,36051,36273,26943]

theorem t6_11_len : t6_11.length = 2048 := by decide +kernel

theorem t6_11_ok : checkFrom 6 22528 t6_11 = true := by decide +kernel

def t6_12 : List Nat :=
  [243,246,252,255,252,246,252,264,513,516,522,525,522,516,522,534,513,246,522,255,522,246,522,264,513,300,522,309,522,300,522,318,513,516,252,255,252,516,252,264,513,516,306,309,306,516,306,534,513,300,306,255,306,300,306,264,513,300,306,309,306,300,306,26943,567,570,576,579,576,570,576,588,108,111,117,120,117,111,117,129,108,570,117,579,117,570,117,588,108,138,117,147,117,138,117,156,108,111,576,579,576,111,576,588,108,111,144,147,144,111,144,129,108,138,144,579,144,138,144,588,108,138,144,147,144,138,144,26943,567,246,576,255,576,246,576,264,108,516,117,525,117,516,117,534,108,246,117,255,117,246,117,264,108,300,117,309,117,300,117,318,108,516,576,255,576,516,576,264,108,516,144,309,144,516,144,534,108,300,144,255,144,300,144,264,108,300,144,309,144,300,144,26943,567,408,576,417,576,408,576,426,108,192,117,201,117,192,117,210,108,408,117,417,117,408,117,426,108,219,117,228,117,219,117,237,108,192,576,417,576,192,576,426,108,192,144,228,144,192,144,210,108,219,144,417,144,219,144,426,108,219,144,228,144,219,144,26943,567,570,252,255,252,570,252,264,108,111,522,525,522,111,522,534,108,570,522,255,522,570,522,264,108,138,522,309,522,138,522,318,108,111,252,255,252,111,252,264,108,111,306,309,306,111,306,534,108,138,306,255,306,138,306,264,108,138,306,309,306,138,306,26943,567,570,414,417,414,570,414,588,108,111,198,201,198,111,198,129,108,570,198,417,198,570,198,588,108,138,198,228,198,138,198,156,108,111,414,417,414,111,414,588,108,111,225,228,225,111,225,129,108,138,225,417,225,138,225,588,108,138,225,228,225,138,225,26943,567,408,414,255,414,408,414,264,108,192,198,525,198,192,198,534,108,408,198,255,198,408,198,264,108,219,198,309,198,219,198,318,108,192,414,255,414,192,414,264,108,192,225,309,225,192,225,534,108,219,225,255,225,219,225,264,108,219,225,309,225,219,225,26943,567,408,414,417,414,408,414,34719,108,192,198,201,198,192,198,34719,108,408,198,417,198,408,198,34719,108,219,198,228,198,219,198,34719,108,192,414,417,414,192,414,34719,108,192,225,228,225,192,225,34719,108,219,225,417,225,219,225,34719,108,219,225,228,225,219,225,26943,567,570,576,579,576,570,576,588,513,516,522,525,522,516,522,534,513,570,522,579,522,570,522,588,513,300,522,309,522,300,522,318,513,516,576,579,576,516,576,588,513,516,306,309,306,516,306,534,513,300,306,579,306,300,306,588,513,300,306,309,306,300,306,26943,567,570,576,579,576,570,576,588,189,192,198,201,198,192,198,210,189,570,198,579,198,570,198,588,189,138,198,147,198,138,198,156,189,192,576,579,576,192,576,588,189,192,144,147,144,192,144,210,189,138,144,579,144,138,144,588,189,138,144,147,144,138,144,26943,567,408,576,417,576,408,576,426,189,516,198,525,198,516,198,534,189,408,198,417,198,408,198,426,189,300,198,309,198,300,198,318,189,516,576,417,576,516,576,426,189,516,144,309,144,516,144,534,189,300,144,417,144,300,144,426,189,300,144,309,144,300,144,26943,567,408,576,417,576,408,576,426,189,192,198,201,198,192,198,210,189,408,198,417,198,408,198,426,189,36051,198,36051,198,36051,198,36015,189,192,576,417,576,192,576,426,189,192,144,210,144,192,144,210,189,417,144,417,144,426,144,426,189,36051,144,36051,144,36051,144,26943,567,570,414,417,414,570,414,588,189,192,522,525,522,192,522,534,189,570,522,417,522,570,522,588,189,138,522,309,522,138,522,318,189,192,414,417,414,192,414,588,189,192,306,309,306,192,306,534,189,138,306,417,306,138,306,588,189,138,306,309,306,138,306,26943,567,570,414,417,414,570,414,588,189,192,198,201,198,192,198,156,189,570,198,417,198,570,198,588,189,138,198,156,198,138,198,156,189,192,414,417,414,192,414,588,189,192,36273,36273,192,192,36273,22191,189,138,417,417,138,138,588,588,189,138,36273,29787,138,138,36273,26943,567,408,414,417,414,408,414,534,189,192,198,525,198,192,198,534,189,408,198,417,198,408,198,318,189,309,198,309,198,318,198,318,189,192,414,417,414,192,414,534,189,192,309,309,192,192,534,534,189,417,417,417,36274,36274,36274,22186,189,309,309,309,36274,29782,36274,26943,567,408,414,417,414,408,414,34719,189,192,198,201,198,192,198,34719,189,408,198,417,198,408,198,34719,189,36051,198,36051,198,36051,198,34719,189,192,414,417,414,192,414,34719,189,192,36273,36303,192,192,36273,34719,189,417,417,417,36274,36298,36274,34719,189,36051,36273,36051,36274,36051,36273,26943,243,246,252,255,252,246,252,264,513,516,522,525,522,516,522,534,513,246,522,255,522,246,522,264,513,300,522,309,522,300,522,318,513,516,252,255,252,516,252,264,513,516,306,309,306,516,306,534,513,300,306,255,306,300,306,264,513,300,306,309,306,300,306,26943,567,570,576,579,576,570,576,588,594,597,603,606,603,597,603,615,594,570,603,579,603,570,603,588,594,462,603,471,603,462,603,480,594,597,576,579,576,597,576,588,594,597,468,471,468,597,468,615,594,462,468,579,468,462,468,588,594,462,468,471,468,462,468,26943,567,246,576,255,576,246,576,264,594,516,603,525,603,516,603,534,594,246,603,255,603,246,603,264,594,300,603,309,603,300,603,318,594,516,576,255,576,516,576,264,594,516,468,309,468,516,468,534,594,300,468,255,468,300,468,264,594,300,468,309,468,300,468,26943,567,408,576,417,576,408,576,426,594,462,603,471,603,462,603,480,594,408,603,417,603,408,603,426,594,462,603,471,603,462,603,480,594,462,576,417,576,462,576,426,594,462,468,471,468,462,468,39039,594,462,468,417,468,462,468,426,594,462,468,471,468,462,468,26943,567,570,252,255,252,570,252,264,594,597,522,525,522,597,522,534,594,570,522,255,522,570,522,264,594,462,522,309,522,462,522,318,594,597,252,255,252,597,252,264,594,597,306,309,306,597,306,534,594,462,306,255,306,462,306,264,594,462,306,309,306,462,306,26943,567,570,414,417,414,570,414,588,594,597,468,471,468,597,468,615,594,570,468,417,468,570,468,588,594,462,468,471,468,462,468,31479,594,597,414,417,414,597,414,588,594,597,468,471,468,597,468,615,594,462,468,417,468,462,468,588,594,462,468,471,468,462,468,26943,567,408,414,255,414,408,414,264,594,462,468,525,468,462,468,534,594,408,468,255,468,408,468,264,594,462,468,309,468,462,468,318,594,462,414,255,414,462,414,264,594,462,468,309,468,462,468,534,594,462,468,255,468,462,468,264,594,462,468,309,468,462,468,26943,567,408,414,417,414,408,414,34719,594,462,468,471,468,462,468,34719,594,408,468,417,468,408,468,34719,594,462,468,471,468,462,468,34719,594,462,414,417,414,462,414,34719,594,462,468,471,468,462,468,34719,594,462,468,417,468,462,468,34719,594,462,468,471,468,462,468,26943,567,570,576,579,576,570,576,588,513,516,522,525,522,516,522,534,513,570,522,579,522,570,522,588,513,300,522,309,522,300,522,318,513,516,576,579,576,516,576,588,513,516,306,309,306,516,306,534,513,300,306,579,306,300,306,588,513,300,306,309,306,300,306,26943,567,570,576,579,576,570,576,588,45603,45603,45603,45603,45603,45603,45603,45603,570,570,579,579,570,570,588,588,45603,31515,45603,31515,45603,31515,45603,31515,576,579,576,579,576,588,576,588,45603,45603,31521,31521,45603,45603,31521,31521,579,579,579,579,588,588,588,588,45603,31515,31521,31515,45603,31515,31521,26943,567,408,576,417,576,408,576,426,516,516,525,525,516,516,534,534,408,408,417,417,408,408,426,426,300,300,309,309,300,300,318,318,576,516,576,417,576,516,576,426,516,516,309,309,516,516,534,534,300,300,417,417,300,300,426,426,300,300,309,309,300,300,45084,26943,567,408,576,417,576,408,576,426,45603,39111,45603,39111,45603,39111,45603,39111,408,408,417,417,408,408,426,426,45603,36051,45603,36051,45603,36051,45603,36015,576,417,576,417,576,426,576,426,45603,39111,31521,39111,45603,39111,31521,39039,417,417,417,417,426,426,426,426,45603,36051,31521,36051,45603,36051,31521,26943,567,570,414,417,414,570,414,588,522,525,522,525,522,534,522,534,522,570,522,417,522,570,522,588,522,309,522,309,522,318,522,318,414,417,414,417,414,588,414,588,306,309,306,309,306,534,306,534,306,417,306,417,306,588,306,588,306,309,306,309,306,45264,306,26943,567,570,414,417,414,570,414,588,45603,45603,39117,39117,45603,45603,39117,39117,570,570,417,417,570,570,588,588,45603,31515,39117,31515,45603,31515,39117,31479,414,417,414,417,414,588,414,588,45603,45603,36273,36273,45603,45603,36273,22191,417,417,417,417,588,588,588,588,45603,31515,36273,29787,45603,31515,36273,26943,567,408,414,417,414,408,414,534,525,525,525,525,534,534,534,534,408,408,417,417,408,408,318,318,309,309,309,309,318,318,318,318,414,417,414,417,414,534,414,534,309,309,309,309,534,534,534,534,417,417,417,417,36274,36274,36274,22186,309,309,309,309,36274,29782,36274,26943,567,408,414,417,414,408,414,34719,45603,39111,39117,39111,45603,39111,39117,34719,408,408,417,417,408,408,43789,34719,45603,36051,39117,36051,45603,36051,39117,34719,414,417,414,417,414,43969,414,34719,45603,39111,36273,36303,45603,39111,36273,34719,417,417,417,417,36274,36298,36274,34719,45603,36051,36273,36051,45603,36051,36273,26943]

theorem t6_12_len : t6_12.length = 2048 := by decide +kernel

theorem t6_12_ok : checkFrom 6 24576 t6_12 = true := by decide +kernel

def t6_13 : List Nat :=
  [243,489,252,498,252,489,252,507,513,516,522,525,522,516,522,534,513,489,522,498,522,489,522,507,513,138,522,147,522,138,522,156,513,516,252,498,252,516,252,507,513,516,306,147,306,516,306,534,513,138,306,498,306,138,306,507,513,138,306,147,306,138,306,26943,567,570,576,579,576,570,576,588,594,111,603,120,603,111,603,129,594,570,603,579,603,570,603,588,594,138,603,147,603,138,603,156,594,111,576,579,576,111,576,588,594,111,468,147,468,111,468,129,594,138,468,579,468,138,468,588,594,138,468,147,468,138,468,26943,567,489,576,498,576,489,576,507,594,516,603,525,603,516,603,534,594,489,603,498,603,489,603,507,594,219,603,228,603,219,603,237,594,516,576,498,576,516,576,507,594,516,468,228,468,516,468,534,594,219,468,498,468,219,468,507,594,219,468,228,468,219,468,26943,567,192,576,201,576,192,576,210,594,192,603,201,603,192,603,210,594,219,603,228,603,219,603,237,594,219,603,228,603,219,603,237,594,192,576,228,576,192,576,210,594,192,468,228,468,192,468,210,594,219,468,228,468,219,468,39034,594,219,468,228,468,219,468,26943,567,570,252,498,252,570,252,507,594,111,522,525,522,111,522,534,594,570,522,498,522,570,522,507,594,138,522,228,522,138,522,156,594,111,252,498,252,111,252,507,594,111,306,228,306,111,306,534,594,138,306,498,306,138,306,507,594,138,306,228,306,138,306,26943,567,570,414,201,414,570,414,588,594,111,468,201,468,111,468,129,594,570,468,228,468,570,468,588,594,138,468,228,468,138,468,156,594,111,414,228,414,111,414,588,594,111,468,228,468,111,468,129,594,138,468,228,468,138,468,588,594,138,468,228,468,138,468,26943,567,192,414,498,414,192,414,507,594,192,468,525,468,192,468,534,594,219,468,498,468,219,468,507,594,219,468,228,468,219,468,31474,594,192,414,498,414,192,414,507,594,192,468,228,468,192,468,534,594,219,468,498,468,219,468,507,594,219,468,228,468,219,468,26943,567,192,414,201,414,192,414,34719,594,192,468,201,468,192,468,34719,594,219,468,228,468,219,468,34719,594,219,468,228,468,219,468,34719,594,192,414,228,414,192,414,34719,594,192,468,228,468,192,468,34719,594,219,468,228,468,219,468,34719,594,219,468,228,468,219,468,26943,567,570,576,579,576,570,576,588,513,516,522,525,522,516,522,534,513,570,522,579,522,570,522,588,513,138,522,147,522,138,522,156,513,516,576,579,576,516,576,588,513,516,306,147,306,516,306,534,513,138,306,579,306,138,306,588,513,138,306,147,306,138,306,26943,567,570,576,579,576,570,576,588,192,192,201,201,192,192,210,210,570,570,579,579,570,570,588,588,138,138,147,147,138,138,156,156,576,192,576,579,576,192,576,588,192,192,147,147,192,192,210,210,138,138,579,579,138,138,588,588,138,138,147,147,138,138,38604,26943,567,516,576,525,576,516,576,534,516,516,525,525,516,516,534,534,45604,45604,45604,45604,45604,45604,45604,45604,45604,31510,45604,31510,45604,31510,45604,31510,576,516,576,534,576,516,576,534,516,516,534,534,516,516,534,534,45604,45604,45604,45604,31522,31522,31522,31522,45604,31510,45604,31510,31522,31510,31522,26943,567,192,576,201,576,192,576,210,192,192,201,201,192,192,210,210,45604,39106,45604,39106,45604,39106,45604,39106,45604,36051,45604,36051,45604,36051,45604,36015,576,192,576,210,576,192,576,210,192,192,210,210,192,192,210,210,45604,39106,45604,39106,31522,39106,31522,39034,45604,36051,45604,36051,31522,36051,31522,26943,567,570,414,525,414,570,414,588,522,192,522,525,522,192,522,534,522,570,522,588,522,570,522,588,522,138,522,156,522,138,522,156,414,192,414,588,414,192,414,588,306,192,306,534,306,192,306,534,306,138,306,588,306,138,306,588,306,138,306,22584,306,138,306,26943,567,570,414,201,414,570,414,588,192,192,201,201,192,192,156,156,570,570,588,588,570,570,588,588,138,138,156,156,138,138,156,156,414,192,414,588,414,192,414,588,192,192,36273,36273,192,192,36273,22191,138,138,588,588,138,138,588,588,138,138,36273,29787,138,138,36273,26943,567,192,414,525,414,192,414,534,192,192,525,525,192,192,534,534,45604,45604,45604,45604,39118,39118,39118,39118,45604,31510,45604,31510,39118,31510,39118,31474,414,192,414,534,414,192,414,534,192,192,534,534,192,192,534,534,45604,45604,45604,45604,36274,36274,36274,22186,45604,31510,45604,31510,36274,29782,36274,26943,567,192,414,201,414,192,414,34719,192,192,201,201,192,192,30829,34719,45604,39106,45604,39106,39118,39106,39118,34719,45604,36051,45604,36051,39118,36051,39118,34719,414,192,414,21289,414,192,414,34719,192,192,36273,36303,192,192,36273,34719,45604,39106,45604,39106,36274,36298,36274,34719,45604,36051,36273,36051,36274,36051,36273,26943,243,489,252,498,252,489,252,507,513,516,522,525,522,516,522,534,513,489,522,498,522,489,522,507,513,43827,522,43827,522,43827,522,43791,513,516,252,498,252,516,252,507,513,516,306,534,306,516,306,534,513,498,306,498,306,507,306,507,513,43827,306,43827,306,43827,306,26943,567,570,576,579,576,570,576,588,594,597,603,606,603,597,603,615,594,570,603,579,603,570,603,588,594,43827,603,43827,603,43827,603,43791,594,597,576,579,576,597,576,588,594,597,468,615,468,597,468,615,594,579,468,579,468,588,468,588,594,43827,468,43827,468,43827,468,26943,567,489,576,498,576,489,576,507,594,516,603,525,603,516,603,534,594,489,603,498,603,489,603,507,594,43827,603,43827,603,43827,603,43791,594,516,576,498,576,516,576,507,594,516,468,534,468,516,468,534,594,498,468,498,468,507,468,507,594,43827,468,43827,468,43827,468,26943,567,45159,576,45159,576,45159,576,45087,594,45159,603,45159,603,45159,603,45087,594,45159,603,45159,603,45159,603,45087,594,43827,603,43827,603,43827,603,43791,594,45159,576,45159,576,45159,576,45087,594,45159,468,45159,468,45159,468,45087,594,45159,468,45159,468,45159,468,45087,594,43827,468,43827,468,43827,468,26943,567,570,252,498,252,570,252,507,594,597,522,525,522,597,522,534,594,570,522,498,522,570,522,507,594,43827,522,43827,522,43827,522,43791,594,597,252,498,252,597,252,507,594,597,306,534,306,597,306,534,594,498,306,498,306,507,306,507,594,43827,306,43827,306,43827,306,26943,567,570,414,588,414,570,414,588,594,597,468,615,468,597,468,615,594,570,468,588,468,570,468,588,594,43827,468,43827,468,43827,468,43791,594,597,414,588,414,597,414,588,594,597,468,615,468,597,468,615,594,588,468,588,468,588,468,588,594,43827,468,43827,468,43827,468,26943,567,498,414,498,414,507,414,507,594,525,468,525,468,534,468,534,594,498,468,498,468,507,468,507,594,43827,468,43827,468,43827,468,43791,594,498,414,498,414,507,414,507,594,534,468,534,468,534,468,534,594,498,468,498,468,507,468,507,594,43827,468,43827,468,43827,468,26943,567,45159,414,45159,414,45159,414,34719,594,45159,468,45159,468,45159,468,34719,594,45159,468,45159,468,45159,468,34719,594,43827,468,43827,468,43827,468,34719,594,45159,414,45159,414,45159,414,34719,594,45159,468,45159,468,45159,468,34719,594,45159,468,45159,468,45159,468,34719,594,43827,468,43827,468,43827,468,26943,567,570,576,579,576,570,576,588,513,516,522,525,522,516,522,534,513,570,522,579,522,570,522,588,513,43827,522,43827,522,43827,522,43791,513,516,576,579,576,516,576,588,513,516,306,534,306,516,306,534,513,579,306,579,306,588,306,588,513,43827,306,43827,306,43827,306,26943,567,570,576,579,576,570,576,588,45603,45627,45603,45627,45603,45627,45603,45627,570,570,579,579,570,570,588,588,45603,43827,45603,43827,45603,43827,45603,43791,576,579,576,579,576,588,576,588,45603,45627,31521,45627,45603,45627,31521,45519,579,579,579,579,588,588,588,588,45603,43827,31521,43827,45603,43827,31521,26943,567,516,576,525,576,516,576,534,516,516,525,525,516,516,534,534,45604,45622,45604,45622,45604,45622,45604,45622,45604,43827,45604,43827,45604,43827,45604,43791,576,516,576,534,576,516,576,534,516,516,534,534,516,516,534,534,45604,45622,45604,45622,31522,45622,31522,45514,45604,43827,45604,43827,31522,43827,31522,26943,567,45159,576,45159,576,45159,576,45087,45603,45159,45603,45159,45603,45159,45603,45087,45604,45159,45604,45159,45604,45159,45604,45087,45603,36051,45603,36051,45603,36051,45603,36015,576,45159,576,45159,576,45159,576,45087,45603,45159,31521,45159,45603,45159,31521,45087,45604,45159,45604,45159,31522,45159,31522,45087,45603,36051,31521,36051,45603,36051,31521,26943,567,570,414,525,414,570,414,588,522,525,522,525,522,534,522,534,522,570,522,588,522,570,522,588,522,43827,522,43827,522,43827,522,43791,414,588,414,588,414,588,414,588,306,534,306,534,306,534,306,534,306,588,306,588,306,588,306,588,306,43827,306,43827,306,43827,306,26943,567,570,414,588,414,570,414,588,45603,45627,39117,45627,45603,45627,39117,44439,570,570,588,588,570,570,588,588,45603,43827,39117,43827,45603,43827,39117,43791,414,588,414,588,414,588,414,588,45603,45627,36273,45627,45603,45627,36273,22191,588,588,588,588,588,588,588,588,45603,43827,36273,43827,45603,43827,36273,26943,567,525,414,525,414,534,414,534,525,525,525,525,534,534,534,534,45604,45622,45604,45622,39118,45622,39118,44434,45604,43827,45604,43827,39118,43827,39118,43791,414,534,414,534,414,534,414,534,534,534,534,534,534,534,534,534,45604,45622,45604,45622,36274,45622,36274,22186,45604,43827,45604,43827,36274,43827,36274,26943,567,45159,414,45159,414,45159,414,34719,45603,45159,39117,45159,45603,45159,39117,34719,45604,45159,45604,45159,39118,45159,39118,34719,45603,36051,39117,36051,45603,36051,39117,34719,414,45159,414,45159,414,45159,414,34719,45603,45159,36273,45159,45603,45159,36273,34719,45604,45159,45604,45159,36274,45159,36274,34719,45603,36051,36273,36051,45603,36051,36273,26943]

theorem t6_13_len : t6_13.length = 2048 := by decide +kernel

theorem t6_13_ok : checkFrom 6 26624 t6_13 = true := by decide +kernel

def t6_14 : List Nat :=
  [243,246,495,498,495,246,495,264,513,516,522,525,522,516,522,129,513,246,522,498,522,246,522,264,513,300,522,147,522,300,522,318,513,516,495,498,495,516,495,264,513,516,144,147,144,516,144,129,513,300,144,498,144,300,144,264,513,300,144,147,144,300,144,26943,567,570,576,579,576,570,576,426,594,597,117,120,117,597,117,129,594,570,117,579,117,570,117,426,594,462,117,147,117,462,117,156,594,597,576,579,576,597,576,426,594,597,144,147,144,597,144,129,594,462,144,579,144,462,144,426,594,462,144,147,144,462,144,26943,567,246,576,498,576,246,576,264,594,516,117,525,117,516,117,210,594,246,117,498,117,246,117,264,594,300,117,228,117,300,117,318,594,516,576,498,576,516,576,264,594,516,144,228,144,516,144,210,594,300,144,498,144,300,144,264,594,300,144,228,144,300,144,26943,567,408,576,201,576,408,576,426,594,462,117,201,117,462,117,210,594,408,117,228,117,408,117,426,594,462,117,228,117,462,117,237,594,462,576,228,576,462,576,426,594,462,144,228,144,462,144,210,594,462,144,228,144,462,144,426,594,462,144,228,144,462,144,26943,567,570,495,498,495,570,495,264,594,597,522,525,522,597,522,129,594,570,522,498,522,570,522,264,594,462,522,228,522,462,522,318,594,597,495,498,495,597,495,264,594,597,225,228,225,597,225,129,594,462,225,498,225,462,225,264,594,462,225,228,225,462,225,26943,567,570,198,201,198,570,198,129,594,597,198,201,198,597,198,129,594,570,198,228,198,570,198,156,594,462,198,228,198,462,198,156,594,597,225,228,225,597,225,129,594,597,225,228,225,597,225,129,594,462,225,228,225,462,225,38999,594,462,225,228,225,462,225,26943,567,408,198,498,198,408,198,264,594,462,198,525,198,462,198,318,594,408,198,498,198,408,198,264,594,462,198,228,198,462,198,318,594,462,225,498,225,462,225,264,594,462,225,228,225,462,225,31439,594,462,225,498,225,462,225,264,594,462,225,228,225,462,225,26943,567,408,198,201,198,408,198,34719,594,462,198,201,198,462,198,34719,594,408,198,228,198,408,198,34719,594,462,198,228,198,462,198,34719,594,462,225,228,225,462,225,34719,594,462,225,228,225,462,225,34719,594,462,225,228,225,462,225,34719,594,462,225,228,225,462,225,26943,567,570,576,579,576,570,576,426,513,516,522,525,522,516,522,210,513,570,522,579,522,570,522,426,513,300,522,147,522,300,522,318,513,516,576,579,576,516,576,426,513,516,144,147,144,516,144,210,513,300,144,579,144,300,144,426,513,300,144,147,144,300,144,26943,567,570,576,579,576,570,576,426,198,201,198,201,198,210,198,210,198,570,198,579,198,570,198,426,198,147,198,147,198,156,198,156,576,579,576,579,576,426,576,426,144,147,144,147,144,210,144,210,144,579,144,579,144,426,144,426,144,147,144,147,144,38784,144,26943,567,408,576,525,576,408,576,426,198,516,198,525,198,516,198,210,198,408,198,426,198,408,198,426,198,300,198,318,198,300,198,318,576,516,576,426,576,516,576,426,144,516,144,210,144,516,144,210,144,300,144,426,144,300,144,426,144,300,144,23664,144,300,144,26943,567,408,576,201,576,408,576,426,198,201,198,201,198,210,198,210,198,408,198,426,198,408,198,426,198,36051,198,36051,198,36051,198,36015,576,426,576,426,576,426,576,426,144,210,144,210,144,210,144,210,144,426,144,426,144,426,144,426,144,36051,144,36051,144,36051,144,26943,567,570,522,525,522,570,522,318,522,525,522,525,522,318,522,318,522,570,522,318,522,570,522,318,522,318,522,318,522,318,522,318,45605,45605,45605,45605,45605,45605,45605,45605,45605,45605,31511,31511,45605,45605,31511,31511,45605,45605,45605,45605,31517,31517,31517,31517,45605,45605,31511,31511,31517,31517,31511,26943,567,570,198,201,198,570,198,156,198,201,198,201,198,156,198,156,198,570,198,156,198,570,198,156,198,156,198,156,198,156,198,156,45605,45605,39107,39107,45605,45605,39107,39107,45605,45605,36273,36273,45605,45605,36273,22191,45605,45605,39107,39107,31517,31517,39107,38999,45605,45605,36273,29787,31517,31517,36273,26943,567,408,198,525,198,408,198,318,198,525,198,525,198,318,198,318,198,408,198,318,198,408,198,318,198,318,198,318,198,318,198,318,45605,45605,45605,45605,39113,39113,39113,39113,45605,45605,31511,31511,39113,39113,31511,31439,45605,45605,45605,45605,36274,36274,36274,22186,45605,45605,31511,31511,36274,29782,36274,26943,567,408,198,201,198,408,198,34719,198,201,198,201,198,31009,198,34719,198,408,198,23449,198,408,198,34719,198,36051,198,36051,198,36051,198,34719,45605,45605,39107,39107,39113,39113,39107,34719,45605,45605,36273,36303,39113,39113,36273,34719,45605,45605,39107,39107,36274,36298,36274,34719,45605,36051,36273,36051,36274,36051,36273,26943,243,246,495,498,495,246,495,264,513,516,522,525,522,516,522,318,513,246,522,498,522,246,522,264,513,300,522,318,522,300,522,318,513,516,495,498,495,516,495,264,513,516,44049,44049,516,516,44049,23487,513,300,498,498,300,300,264,264,513,300,44049,31083,300,300,44049,26943,567,570,576,579,576,570,576,426,594,597,603,606,603,597,603,480,594,570,603,579,603,570,603,426,594,462,603,480,603,462,603,480,594,597,576,579,576,597,576,426,594,597,44049,44049,597,597,44049,23487,594,462,579,579,462,462,426,426,594,462,44049,31083,462,462,44049,26943,567,246,576,498,576,246,576,264,594,516,603,525,603,516,603,318,594,246,603,498,603,246,603,264,594,300,603,318,603,300,603,318,594,516,576,498,576,516,576,264,594,516,44049,44049,516,516,44049,23487,594,300,498,498,300,300,264,264,594,300,44049,31083,300,300,44049,26943,567,408,576,426,576,408,576,426,594,462,603,480,603,462,603,480,594,408,603,426,603,408,603,426,594,462,603,480,603,462,603,480,594,462,576,426,576,462,576,426,594,462,44049,44049,462,462,44049,23487,594,462,426,426,462,462,426,426,594,462,44049,31083,462,462,44049,26943,567,570,495,498,495,570,495,264,594,597,522,525,522,597,522,318,594,570,522,498,522,570,522,264,594,462,522,318,522,462,522,318,594,597,495,498,495,597,495,264,594,597,44049,44049,597,597,44049,23487,594,462,498,498,462,462,264,264,594,462,44049,31083,462,462,44049,26943,567,570,45381,45381,570,570,45381,23703,594,597,45381,45381,597,597,45381,23703,594,570,45381,45381,570,570,45381,23703,594,462,45381,45381,462,462,45381,23703,594,597,45381,45381,597,597,45381,23703,594,597,44049,44049,597,597,44049,23487,594,462,45381,45381,462,462,45381,23703,594,462,44049,31083,462,462,44049,26943,567,408,498,498,408,408,264,264,594,462,525,525,462,462,318,318,594,408,498,498,408,408,264,264,594,462,318,318,462,462,318,318,594,462,498,498,462,462,264,264,594,462,44049,44049,462,462,44049,23487,594,462,498,498,462,462,264,264,594,462,44049,31083,462,462,44049,26943,567,408,45381,38895,408,408,45381,34719,594,462,45381,38895,462,462,45381,34719,594,408,45381,38895,408,408,45381,34719,594,462,45381,35619,462,462,45381,34719,594,462,45381,38895,462,462,45381,34719,594,462,44049,38895,462,462,44049,34719,594,462,45381,38895,462,462,45381,34719,594,462,44049,31083,462,462,44049,26943,567,570,576,579,576,570,576,426,513,516,522,525,522,516,522,318,513,570,522,579,522,570,522,426,513,300,522,318,522,300,522,318,513,516,576,579,576,516,576,426,513,516,44049,44049,516,516,44049,23487,513,300,579,579,300,300,426,426,513,300,44049,31083,300,300,44049,26943,567,570,576,579,576,570,576,426,45603,45603,45633,45633,45603,45603,45633,45633,570,570,579,579,570,570,426,426,45603,31515,45633,31515,45603,31515,45633,30399,576,579,576,579,576,426,576,426,45603,45603,44049,44049,45603,45603,44049,23487,579,579,579,579,426,426,426,426,45603,31515,44049,31083,45603,31515,44049,26943,567,408,576,525,576,408,576,426,516,516,525,525,516,516,318,318,408,408,426,426,408,408,426,426,300,300,318,318,300,300,318,318,576,516,576,426,576,516,576,426,516,516,44049,44049,516,516,44049,23487,300,300,426,426,300,300,426,426,300,300,44049,31083,300,300,44049,26943,567,408,576,426,576,408,576,426,45603,39111,45633,39111,45603,39111,45633,36879,408,408,426,426,408,408,426,426,45603,36051,45633,36051,45603,36051,45633,36015,576,426,576,426,576,426,576,426,45603,39111,44049,39111,45603,39111,44049,23487,426,426,426,426,426,426,426,426,45603,36051,44049,36051,45603,36051,44049,26943,567,570,522,525,522,570,522,318,522,525,522,525,522,318,522,318,522,570,522,318,522,570,522,318,522,318,522,318,522,318,522,318,45605,45605,45623,45623,45605,45605,45623,45623,45605,45605,44049,44049,45605,45605,44049,23487,45605,45605,45623,45623,31517,31517,45623,45479,45605,45605,44049,31083,31517,31517,44049,26943,567,570,45381,45381,570,570,45381,23703,45603,45603,45381,45381,45603,45603,45381,23703,570,570,45381,45381,570,570,45381,23703,45603,31515,45381,31515,45603,31515,45381,23703,45605,45605,45381,45381,45605,45605,45381,23703,45603,45603,36273,36273,45603,45603,36273,22191,45605,45605,45381,45381,31517,31517,45381,23703,45603,31515,36273,29787,45603,31515,36273,26943,567,408,525,525,408,408,318,318,525,525,525,525,318,318,318,318,408,408,318,318,408,408,318,318,318,318,318,318,318,318,318,318,45605,45605,45623,45623,39113,39113,45623,44399,45605,45605,44049,44049,39113,39113,44049,23487,45605,45605,45623,45623,36274,36274,36274,22186,45605,45605,44049,31083,36274,29782,44049,26943,567,408,45381,38895,408,408,45381,34719,45603,39111,45381,38895,45603,39111,45381,34719,408,408,45381,38895,408,408,45381,34719,45603,36051,45381,36051,45603,36051,45381,34719,45605,45605,45381,38895,39113,39113,45381,34719,45603,39111,36273,36303,45603,39111,36273,34719,45605,45605,45381,38895,36274,36298,45381,34719,45603,36051,36273,36051,45603,36051,36273,26943]

theorem t6_14_len : t6_14.length = 2048 := by decide +kernel

theorem t6_14_ok : checkFrom 6 28672 t6_14 = true := by decide +kernel

def t6_15 : List Nat :=
  [243,489,495,498,495,489,495,129,513,516,522,525,522,516,522,129,513,489,522,498,522,489,522,156,513,147,522,147,522,156,522,156,513,516,495,498,495,516,495,129,513,516,147,147,516,516,129,129,513,498,498,498,44050,44050,44050,23482,513,147,147,147,44050,31078,44050,26943,567,570,576,579,576,570,576,129,594,597,603,120,603,597,603,129,594,570,603,579,603,570,603,156,594,147,603,147,603,156,603,156,594,597,576,579,576,597,576,129,594,597,147,147,597,597,129,129,594,579,579,579,44050,44050,44050,23482,594,147,147,147,44050,31078,44050,26943,567,489,576,498,576,489,576,210,594,516,603,525,603,516,603,210,594,489,603,498,603,489,603,237,594,228,603,228,603,237,603,237,594,516,576,498,576,516,576,210,594,516,228,228,516,516,210,210,594,498,498,498,44050,44050,44050,23482,594,228,228,228,44050,31078,44050,26943,567,201,576,201,576,210,576,210,594,201,603,201,603,210,603,210,594,228,603,228,603,237,603,237,594,228,603,228,603,237,603,237,594,228,576,228,576,210,576,210,594,228,228,228,210,210,210,210,594,228,228,228,44050,44050,44050,23482,594,228,228,228,44050,31078,44050,26943,567,570,495,498,495,570,495,129,594,597,522,525,522,597,522,129,594,570,522,498,522,570,522,156,594,228,522,228,522,156,522,156,594,597,495,498,495,597,495,129,594,597,228,228,597,597,129,129,594,498,498,498,44050,44050,44050,23482,594,228,228,228,44050,31078,44050,26943,567,570,201,201,570,570,129,129,594,597,201,201,597,597,129,129,594,570,228,228,570,570,156,156,594,228,228,228,156,156,156,156,594,597,228,228,597,597,129,129,594,597,228,228,597,597,129,129,594,228,228,228,44050,44050,44050,23482,594,228,228,228,44050,31078,44050,26943,567,498,498,498,45382,45382,45382,23698,594,525,525,525,45382,45382,45382,23698,594,498,498,498,45382,45382,45382,23698,594,228,228,228,45382,45382,45382,23698,594,498,498,498,45382,45382,45382,23698,594,228,228,228,45382,45382,45382,23698,594,498,498,498,44050,44050,44050,23482,594,228,228,228,44050,31078,44050,26943,567,201,201,201,45382,38890,45382,34719,594,201,201,201,45382,38890,45382,34719,594,228,228,228,45382,38890,45382,34719,594,228,228,228,45382,35614,45382,34719,594,228,228,228,45382,38890,45382,34719,594,228,228,228,45382,38890,45382,34719,594,228,228,228,44050,38890,44050,34719,594,228,228,228,44050,31078,44050,26943,567,570,576,579,576,570,576,210,513,516,522,525,522,516,522,210,513,570,522,579,522,570,522,156,513,147,522,147,522,156,522,156,513,516,576,579,576,516,576,210,513,516,147,147,516,516,210,210,513,579,579,579,44050,44050,44050,23482,513,147,147,147,44050,31078,44050,26943,567,570,576,579,576,570,576,210,201,201,201,201,210,210,210,210,570,570,579,579,570,570,156,156,147,147,147,147,156,156,156,156,576,579,576,579,576,210,576,210,147,147,147,147,210,210,210,210,579,579,579,579,44050,44050,44050,23482,147,147,147,147,44050,31078,44050,26943,567,516,576,525,576,516,576,210,516,516,525,525,516,516,210,210,45604,45604,45604,45604,45634,45634,45634,45634,45604,31510,45604,31510,45634,31510,45634,30394,576,516,576,210,576,516,576,210,516,516,210,210,516,516,210,210,45604,45604,45604,45604,44050,44050,44050,23482,45604,31510,45604,31510,44050,31078,44050,26943,567,201,576,201,576,210,576,210,201,201,201,201,210,210,210,210,45604,39106,45604,39106,45634,39106,45634,36874,45604,36051,45604,36051,45634,36051,45634,36015,576,210,576,210,576,210,576,210,210,210,210,210,210,210,210,210,45604,39106,45604,39106,44050,39106,44050,23482,45604,36051,45604,36051,44050,36051,44050,26943,567,570,522,525,522,570,522,156,522,525,522,525,522,156,522,156,522,570,522,156,522,570,522,156,522,156,522,156,522,156,522,156,45605,45605,45605,45605,45629,45629,45629,45629,45605,45605,31511,31511,45629,45629,31511,30359,45605,45605,45605,45605,44050,44050,44050,23482,45605,45605,31511,31511,44050,31078,44050,26943,567,570,201,201,570,570,156,156,201,201,201,201,156,156,156,156,570,570,156,156,570,570,156,156,156,156,156,156,156,156,156,156,45605,45605,39107,39107,45629,45629,39107,36839,45605,45605,36273,36273,45629,45629,36273,22191,45605,45605,39107,39107,44050,44050,44050,23482,45605,45605,36273,29787,44050,31078,36273,26943,567,525,525,525,45382,45382,45382,23698,525,525,525,525,45382,45382,45382,23698,45604,45604,45604,45604,45382,45382,45382,23698,45604,31510,45604,31510,45382,31510,45382,23698,45605,45605,45605,45605,45382,45382,45382,23698,45605,45605,31511,31511,45382,45382,45382,23698,45604,45604,45604,45604,36274,36274,36274,22186,45604,31510,45604,31510,36274,29782,36274,26943,567,201,201,201,45382,38890,45382,34719,201,201,201,201,45382,38890,45382,34719,45604,39106,45604,39106,45382,38890,45382,34719,45604,36051,45604,36051,45382,36051,45382,34719,45605,45605,39107,39107,45382,38890,45382,34719,45605,45605,36273,36303,45382,38890,36273,34719,45604,39106,45604,39106,36274,36298,36274,34719,45604,36051,36273,36051,36274,36051,36273,26943,243,489,495,498,495,489,495,42495,513,516,522,525,522,516,522,42495,513,489,522,498,522,489,522,42495,513,43827,522,43827,522,43827,522,42495,513,516,495,498,495,516,495,42495,513,516,44049,44115,516,516,44049,42495,513,498,498,498,44050,44110,44050,42495,513,43827,44049,43827,44050,43827,44049,26943,567,570,576,579,576,570,576,42495,594,597,603,606,603,597,603,42495,594,570,603,579,603,570,603,42495,594,43827,603,43827,603,43827,603,42495,594,597,576,579,576,597,576,42495,594,597,44049,44115,597,597,44049,42495,594,579,579,579,44050,44110,44050,42495,594,43827,44049,43827,44050,43827,44049,26943,567,489,576,498,576,489,576,42495,594,516,603,525,603,516,603,42495,594,489,603,498,603,489,603,42495,594,43827,603,43827,603,43827,603,42495,594,516,576,498,576,516,576,42495,594,516,44049,44115,516,516,44049,42495,594,498,498,498,44050,44110,44050,42495,594,43827,44049,43827,44050,43827,44049,26943,567,45159,576,45159,576,45159,576,42495,594,45159,603,45159,603,45159,603,42495,594,45159,603,45159,603,45159,603,42495,594,43827,603,43827,603,43827,603,42495,594,45159,576,45159,576,45159,576,42495,594,45159,44049,45159,33674,45159,44049,42495,594,45159,33854,45159,44050,45159,44050,42495,594,43827,44049,43827,44050,43827,44049,26943,567,570,495,498,495,570,495,42495,594,597,522,525,522,597,522,42495,594,570,522,498,522,570,522,42495,594,43827,522,43827,522,43827,522,42495,594,597,495,498,495,597,495,42495,594,597,44049,44115,597,597,44049,42495,594,498,498,498,44050,44110,44050,42495,594,43827,44049,43827,44050,43827,44049,26943,567,570,45381,45411,570,570,45381,42495,594,597,45381,45411,597,597,45381,42495,594,570,45381,45411,570,570,45381,42495,594,43827,45381,43827,34754,43827,45381,42495,594,597,45381,45411,597,597,45381,42495,594,597,44049,44115,597,597,44049,42495,594,35114,45381,45411,44050,44110,45381,42495,594,43827,44049,43827,44050,43827,44049,26943,567,498,498,498,45382,45406,45382,42495,594,525,525,525,45382,45406,45382,42495,594,498,498,498,45382,45406,45382,42495,594,43827,26294,43827,45382,43827,45382,42495,594,498,498,498,45382,45406,45382,42495,594,27554,44049,44115,45382,45406,44049,42495,594,498,498,498,44050,44110,44050,42495,594,43827,44049,43827,44050,43827,44049,26943,567,45159,45381,45159,45382,45159,45381,34719,594,45159,45381,45159,45382,45159,45381,34719,594,45159,45381,45159,45382,45159,45381,34719,594,43827,45381,43827,45382,43827,45381,34719,594,45159,45381,45159,45382,45159,45381,34719,594,45159,44049,45159,45382,45159,44049,34719,594,45159,45381,45159,44050,45159,45381,34719,594,43827,44049,43827,44050,43827,44049,26943,567,570,576,579,576,570,576,42495,513,516,522,525,522,516,522,42495,513,570,522,579,522,570,522,42495,513,43827,522,43827,522,43827,522,42495,513,516,576,579,576,516,576,42495,513,516,44049,44115,516,516,44049,42495,513,579,579,579,44050,44110,44050,42495,513,43827,44049,43827,44050,43827,44049,26943,567,570,576,579,576,570,576,42495,45603,45627,45633,45627,45603,45627,45633,42495,570,570,579,579,570,570,36014,42495,45603,43827,45633,43827,45603,43827,45633,42495,576,579,576,579,576,36194,576,42495,45603,45627,44049,44115,45603,45627,44049,42495,579,579,579,579,44050,44110,44050,42495,45603,43827,44049,43827,45603,43827,44049,26943,567,516,576,525,576,516,576,42495,516,516,525,525,516,516,29534,42495,45604,45622,45604,45622,45634,45622,45634,42495,45604,43827,45604,43827,45634,43827,45634,42495,576,516,576,21074,576,516,576,42495,516,516,44049,44115,516,516,44049,42495,45604,45622,45604,45622,44050,44110,44050,42495,45604,43827,44049,43827,44050,43827,44049,26943,567,45159,576,45159,576,45159,576,42495,45603,45159,45633,45159,45603,45159,45633,42495,45604,45159,45604,45159,45634,45159,45634,42495,45603,36051,45633,36051,45603,36051,45633,42495,576,45159,576,45159,576,45159,576,42495,45603,45159,44049,45159,45603,45159,44049,42495,45604,45159,45604,45159,44050,45159,44050,42495,45603,36051,44049,36051,45603,36051,44049,26943,567,570,522,525,522,570,522,42495,522,525,522,525,522,29714,522,42495,522,570,522,22154,522,570,522,42495,522,43827,522,43827,522,43827,522,42495,45605,45605,45623,45623,45629,45629,45623,42495,45605,45605,44049,44115,45629,45629,44049,42495,45605,45605,45623,45623,44050,44110,44050,42495,45605,43827,44049,43827,44050,43827,44049,26943,567,570,45381,45411,570,570,45381,42495,45603,45627,45381,45411,45603,45627,45381,42495,570,570,45381,45411,570,570,45381,42495,45603,43827,45381,43827,45603,43827,45381,42495,45605,45605,45381,45411,45629,45629,45381,42495,45603,45627,36273,44115,45603,45627,36273,42495,45605,45605,45381,45411,44050,44110,45381,42495,45603,43827,36273,43827,45603,43827,36273,26943,567,525,525,525,45382,45406,45382,42495,525,525,525,525,45382,45406,45382,42495,45604,45622,45604,45622,45382,45406,45382,42495,45604,43827,45604,43827,45382,43827,45382,42495,45605,45605,45623,45623,45382,45406,45382,42495,45605,45605,44049,44115,45382,45406,44049,42495,45604,45622,45604,45622,36274,44110,36274,42495,45604,43827,44049,43827,36274,43827,44049,26943,567,45159,45381,45159,45382,45159,45381,34719,45603,45159,45381,45159,45603,45159,45381,34719,45604,45159,45381,45159,45382,45159,45381,34719,45603,36051,45381,36051,45603,36051,45381,34719,45605,45159,45381,45159,45382,45159,45381,34719,45603,45159,36273,45159,45603,45159,36273,34719,45604,45159,45381,45159,36274,45159,45381,34719,45603,36051,36273,36051,45603,36051,36273,26943]

theorem t6_15_len : t6_15.length = 2048 := by decide +kernel

theorem t6_15_ok : checkFrom 6 30720 t6_15 = true := by decide +kernel

theorem all6 (m : Nat) (hm : m < 32768) : answer 6 4 m rules = threeCol 6 m := by
  by_cases h2048 : m < 2048
  · exact cf_right 6 (by omega) t6_0 0 t6_0_ok m (by omega) (by rw [t6_0_len]; omega)
  by_cases h4096 : m < 4096
  · exact cf_right 6 (by omega) t6_1 2048 t6_1_ok m (by omega) (by rw [t6_1_len]; omega)
  by_cases h6144 : m < 6144
  · exact cf_right 6 (by omega) t6_2 4096 t6_2_ok m (by omega) (by rw [t6_2_len]; omega)
  by_cases h8192 : m < 8192
  · exact cf_right 6 (by omega) t6_3 6144 t6_3_ok m (by omega) (by rw [t6_3_len]; omega)
  by_cases h10240 : m < 10240
  · exact cf_right 6 (by omega) t6_4 8192 t6_4_ok m (by omega) (by rw [t6_4_len]; omega)
  by_cases h12288 : m < 12288
  · exact cf_right 6 (by omega) t6_5 10240 t6_5_ok m (by omega) (by rw [t6_5_len]; omega)
  by_cases h14336 : m < 14336
  · exact cf_right 6 (by omega) t6_6 12288 t6_6_ok m (by omega) (by rw [t6_6_len]; omega)
  by_cases h16384 : m < 16384
  · exact cf_right 6 (by omega) t6_7 14336 t6_7_ok m (by omega) (by rw [t6_7_len]; omega)
  by_cases h18432 : m < 18432
  · exact cf_right 6 (by omega) t6_8 16384 t6_8_ok m (by omega) (by rw [t6_8_len]; omega)
  by_cases h20480 : m < 20480
  · exact cf_right 6 (by omega) t6_9 18432 t6_9_ok m (by omega) (by rw [t6_9_len]; omega)
  by_cases h22528 : m < 22528
  · exact cf_right 6 (by omega) t6_10 20480 t6_10_ok m (by omega) (by rw [t6_10_len]; omega)
  by_cases h24576 : m < 24576
  · exact cf_right 6 (by omega) t6_11 22528 t6_11_ok m (by omega) (by rw [t6_11_len]; omega)
  by_cases h26624 : m < 26624
  · exact cf_right 6 (by omega) t6_12 24576 t6_12_ok m (by omega) (by rw [t6_12_len]; omega)
  by_cases h28672 : m < 28672
  · exact cf_right 6 (by omega) t6_13 26624 t6_13_ok m (by omega) (by rw [t6_13_len]; omega)
  by_cases h30720 : m < 30720
  · exact cf_right 6 (by omega) t6_14 28672 t6_14_ok m (by omega) (by rw [t6_14_len]; omega)
  exact cf_right 6 (by omega) t6_15 30720 t6_15_ok m (by omega) (by rw [t6_15_len]; omega)

theorem rightAll : rightTo 6 4 rules = true := by
  unfold rightTo
  rw [List.all_eq_true]
  intro k hk
  have hk' := List.mem_range.mp hk
  show ((List.range (2 ^ ((k + 1) * (k + 1 - 1) / 2))).all fun m =>
    answer (k + 1) 4 m rules == threeCol (k + 1) m) = true
  rw [List.all_eq_true]
  intro m hm
  have hm' := List.mem_range.mp hm
  rw [beq_iff_eq]
  interval_cases k
  · exact all1 m hm'
  · exact all2 m hm'
  · exact all3 m hm'
  · exact all4 m hm'
  · exact all5 m hm'
  · exact all6 m hm'

theorem main : ∃ rules : List Rule, rules.length ≤ 21 ∧ WellFormed 4 false rules = true ∧
    rightTo 6 4 rules = true := by
  refine ⟨rules, ?_, rules_wf, rightAll⟩
  exact Nat.le_of_eq rules_len

end PEqualNP.Outside.L_meta_119918

theorem PEqualNP.Outside.L_meta_119918 : (∃ rules : List PEqualNP.UniformTemplate.Rule, rules.length ≤ 21 ∧ PEqualNP.UniformTemplate.WellFormed 4 false rules = true ∧ PEqualNP.UniformTemplate.rightTo 6 4 rules = true) :=
  PEqualNP.Outside.L_meta_119918.main
