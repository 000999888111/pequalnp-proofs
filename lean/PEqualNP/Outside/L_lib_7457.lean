import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

-- The run lemmas run, run_length, getRel_keep, getRel_last and run_keep and the lemmas
-- testBit_maskOf and threeCol_iff are taken from PEqualNP.Outside.L_meta_119916 (merged on
-- upstream main), with credit to its author.

namespace PEqualNP.Outside.L_lib_7457

open PEqualNP.UniformTemplate

def rules : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.prev 62, PEqualNP.UniformTemplate.Rule.prev 80, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 8 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 19 9, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 1 21, PEqualNP.UniformTemplate.Rule.and 5 22, PEqualNP.UniformTemplate.Rule.ex 1 23, PEqualNP.UniformTemplate.Rule.and 6 22, PEqualNP.UniformTemplate.Rule.ex 1 25, PEqualNP.UniformTemplate.Rule.and 7 2, PEqualNP.UniformTemplate.Rule.ex 2 27, PEqualNP.UniformTemplate.Rule.and 5 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.and 7 3, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.not 28, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 24 26, PEqualNP.UniformTemplate.Rule.and 34 35, PEqualNP.UniformTemplate.Rule.and 33 37, PEqualNP.UniformTemplate.Rule.and 36 38, PEqualNP.UniformTemplate.Rule.and 22 39, PEqualNP.UniformTemplate.Rule.ex 3 40, PEqualNP.UniformTemplate.Rule.ex 2 41, PEqualNP.UniformTemplate.Rule.ex 1 42, PEqualNP.UniformTemplate.Rule.or 4 43, PEqualNP.UniformTemplate.Rule.or 1 17, PEqualNP.UniformTemplate.Rule.and 1 11, PEqualNP.UniformTemplate.Rule.and 46 2, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.and 26 49, PEqualNP.UniformTemplate.Rule.ex 3 50, PEqualNP.UniformTemplate.Rule.not 22, PEqualNP.UniformTemplate.Rule.and 1 52, PEqualNP.UniformTemplate.Rule.not 51, PEqualNP.UniformTemplate.Rule.and 53 54, PEqualNP.UniformTemplate.Rule.and 5 55, PEqualNP.UniformTemplate.Rule.ex 1 56, PEqualNP.UniformTemplate.Rule.or 47 48, PEqualNP.UniformTemplate.Rule.and 55 19, PEqualNP.UniformTemplate.Rule.and 17 57, PEqualNP.UniformTemplate.Rule.or 59 60, PEqualNP.UniformTemplate.Rule.or 58 61, PEqualNP.UniformTemplate.Rule.and 22 24, PEqualNP.UniformTemplate.Rule.and 26 34, PEqualNP.UniformTemplate.Rule.and 64 35, PEqualNP.UniformTemplate.Rule.ex 3 65, PEqualNP.UniformTemplate.Rule.and 63 66, PEqualNP.UniformTemplate.Rule.and 46 3, PEqualNP.UniformTemplate.Rule.not 67, PEqualNP.UniformTemplate.Rule.and 68 69, PEqualNP.UniformTemplate.Rule.ex 3 39, PEqualNP.UniformTemplate.Rule.ex 2 71, PEqualNP.UniformTemplate.Rule.not 72, PEqualNP.UniformTemplate.Rule.and 1 73, PEqualNP.UniformTemplate.Rule.and 5 74, PEqualNP.UniformTemplate.Rule.ex 1 75, PEqualNP.UniformTemplate.Rule.and 74 19, PEqualNP.UniformTemplate.Rule.and 17 76, PEqualNP.UniformTemplate.Rule.or 77 78, PEqualNP.UniformTemplate.Rule.or 70 79, PEqualNP.UniformTemplate.Rule.not 44]

theorem formed : WellFormed 3 true rules = true := by decide +kernel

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

theorem threeCol_iff (n m : Nat) : threeCol n m = true ↔ ∃ c, c < 3 ^ n ∧
    ∀ u, u < n → ∀ v, v < n → (adj m u v && (dig 3 c (u + 1) == dig 3 c (v + 1))) = false := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']

def refOK (j : Nat) : Rule → Bool
  | .and i k => decide (1 ≤ i ∧ i ≤ j ∧ 1 ≤ k ∧ k ≤ j)
  | .or i k => decide (1 ≤ i ∧ i ≤ j ∧ 1 ≤ k ∧ k ≤ j)
  | .not i => decide (1 ≤ i ∧ i ≤ j)
  | .ex _ i => decide (1 ≤ i ∧ i ≤ j)
  | _ => true

theorem eval_congr (n r m : Nat) (prv c1 c2 : List Nat) (j : Nat) (rl : Rule)
    (hr : refOK j rl = true) (h : ∀ i, 1 ≤ i → i ≤ j → getRel c1 i = getRel c2 i) :
    evalRule n r m prv c1 rl = evalRule n r m prv c2 rl := by
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | prev i => rfl
  | and i k =>
    simp only [refOK, decide_eq_true_eq] at hr
    simp only [evalRule]
    rw [h i (by omega) (by omega), h k (by omega) (by omega)]
  | or i k =>
    simp only [refOK, decide_eq_true_eq] at hr
    simp only [evalRule]
    rw [h i (by omega) (by omega), h k (by omega) (by omega)]
  | not i =>
    simp only [refOK, decide_eq_true_eq] at hr
    simp only [evalRule]
    rw [h i hr.1 hr.2]
  | ex a i =>
    simp only [refOK, decide_eq_true_eq] at hr
    simp only [evalRule]
    rw [h i hr.1 hr.2]

theorem round_get (n r m : Nat) (prv : List Nat) (rs : List Rule) (j : Nat) (rl : Rule)
    (hj : rs[j]? = some rl) (hr : refOK j rl = true) :
    getRel (PEqualNP.UniformTemplate.round n r m rs prv) (j + 1) =
      evalRule n r m prv (PEqualNP.UniformTemplate.round n r m rs prv) rl := by
  have hlen : j < rs.length := (List.getElem?_eq_some_iff.mp hj).1
  have hget : rs[j] = rl := (List.getElem?_eq_some_iff.mp hj).2
  have hsplit : rs = rs.take j ++ [rl] ++ rs.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j rs]
    rw [List.drop_eq_getElem_cons hlen, hget]
    simp
  have hround : PEqualNP.UniformTemplate.round n r m rs prv = run n r m prv rs [] := rfl
  have hA : (rs.take j).length = j := by simp; omega
  have hlenA : (run n r m prv (rs.take j) []).length = j := by rw [run_length]; simp [hA]
  have hrun : run n r m prv rs [] = run n r m prv (rs.drop (j + 1))
      (run n r m prv (rs.take j) [] ++ [evalRule n r m prv (run n r m prv (rs.take j) []) rl]) := by
    conv_lhs => rw [hsplit]
    rw [run_append, run_append, run_one]
  rw [hround, hrun, run_keep n r m prv (rs.drop (j + 1)) _ (j + 1) (by omega)
    (by simp [hlenA]), getRel_last _ _ _ (by rw [hlenA])]
  apply eval_congr n r m prv _ _ j rl hr
  intro i h1 h2
  rw [run_keep n r m prv (rs.drop (j + 1)) _ i h1 (by simp [hlenA]; omega),
    getRel_keep _ _ _ h1 (by rw [hlenA]; exact h2)]

def R (n m : Nat) (s : List Nat) : List Nat := PEqualNP.UniformTemplate.round n 3 m rules s

def enc (n : Nat) (x y z : Fin n) : Nat := x.val + n * y.val + n * n * z.val

def B (n m : Nat) (s : List Nat) (j : Nat) (x y z : Fin n) : Bool :=
  (getRel (R n m s) j).testBit (enc n x y z)

theorem enc_lt {n : Nat} (x y z : Fin n) : enc n x y z < n ^ 3 := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  unfold enc
  have h1 : x.val + n * y.val < n * (y.val + 1) := by rw [Nat.mul_succ]; omega
  have h2 : n * (y.val + 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
  have h3 : n * n * (z.val + 1) ≤ n * n * n := Nat.mul_le_mul_left (n * n) (by omega)
  rw [Nat.mul_succ] at h3
  have e : n ^ 3 = n * n * n := by ring
  rw [e]
  omega

theorem dig_enc1 {n : Nat} (x y z : Fin n) : dig n (enc n x y z) 1 = x.val := by
  have hx := x.isLt
  unfold dig enc
  have e : x.val + n * y.val + n * n * z.val = x.val + n * (y.val + n * z.val) := by ring
  rw [e, Nat.sub_self, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem dig_enc2 {n : Nat} (x y z : Fin n) : dig n (enc n x y z) 2 = y.val := by
  have hx := x.isLt
  have hy := y.isLt
  have hn : 0 < n := by omega
  unfold dig enc
  have e : x.val + n * y.val + n * n * z.val = x.val + n * (y.val + n * z.val) := by ring
  rw [e, show 2 - 1 = 1 from rfl, pow_one, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n : Nat} (x y z : Fin n) : dig n (enc n x y z) 3 = z.val := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  have hn : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  unfold dig enc
  have h1 : x.val + n * y.val < n * (y.val + 1) := by rw [Nat.mul_succ]; omega
  have h2 : n * (y.val + 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
  rw [show 3 - 1 = 2 from rfl, pow_two, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega),
    Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig_enc1 {n : Nat} (x y z : Fin n) (v : Nat) (hv : v < n) :
    setDig n (enc n x y z) 1 v = enc n ⟨v, hv⟩ y z := by
  unfold setDig
  rw [dig_enc1]
  unfold enc
  simp only [Nat.sub_self, pow_zero, Nat.mul_one]
  omega

theorem setDig_enc2 {n : Nat} (x y z : Fin n) (v : Nat) (hv : v < n) :
    setDig n (enc n x y z) 2 v = enc n x ⟨v, hv⟩ z := by
  unfold setDig
  rw [dig_enc2]
  unfold enc
  rw [show 2 - 1 = 1 from rfl, pow_one]
  have e : x.val + n * y.val + n * n * z.val = (x.val + n * n * z.val) + y.val * n := by ring
  rw [e, Nat.add_sub_cancel]
  ring

theorem setDig_enc3 {n : Nat} (x y z : Fin n) (v : Nat) (hv : v < n) :
    setDig n (enc n x y z) 3 v = enc n x y ⟨v, hv⟩ := by
  unfold setDig
  rw [dig_enc3]
  unfold enc
  rw [show 3 - 1 = 2 from rfl, pow_two]
  have e : x.val + n * y.val + n * n * z.val = (x.val + n * y.val) + z.val * (n * n) := by ring
  rw [e, Nat.add_sub_cancel]
  ring

theorem tbA (a b t : Nat) : (a &&& b).testBit t = true ↔ (a.testBit t = true ∧ b.testBit t = true) := by
  rw [Nat.testBit_and, Bool.and_eq_true]

theorem tbO (a b t : Nat) : (a ||| b).testBit t = true ↔ (a.testBit t = true ∨ b.testBit t = true) := by
  rw [Nat.testBit_or, Bool.or_eq_true]

theorem tbN {n : Nat} (w : Nat) (x y z : Fin n) :
    ((2 ^ (n ^ 3) - 1) ^^^ w).testBit (enc n x y z) = true ↔ ¬ w.testBit (enc n x y z) = true := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true (enc_lt x y z)]
  cases w.testBit (enc n x y z) <;> simp

theorem tbM {n : Nat} (p : Nat → Bool) (x y z : Fin n) :
    (maskOf (n ^ 3) p).testBit (enc n x y z) = p (enc n x y z) := by
  rw [testBit_maskOf, decide_eq_true (enc_lt x y z)]
  rfl

theorem tbX1 {n : Nat} (w : Nat) (x y z : Fin n) :
    (maskOf (n ^ 3) fun t => (List.range n).any fun v => w.testBit (setDig n t 1 v)).testBit
      (enc n x y z) = true ↔ ∃ v : Fin n, w.testBit (enc n v y z) = true := by
  rw [tbM]
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc1 x y z v hv] at h
    exact ⟨⟨v, hv⟩, h⟩
  · rintro ⟨v, h⟩
    exact ⟨v.val, v.isLt, by rw [setDig_enc1 x y z v.val v.isLt]; exact h⟩

theorem tbX2 {n : Nat} (w : Nat) (x y z : Fin n) :
    (maskOf (n ^ 3) fun t => (List.range n).any fun v => w.testBit (setDig n t 2 v)).testBit
      (enc n x y z) = true ↔ ∃ v : Fin n, w.testBit (enc n x v z) = true := by
  rw [tbM]
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc2 x y z v hv] at h
    exact ⟨⟨v, hv⟩, h⟩
  · rintro ⟨v, h⟩
    exact ⟨v.val, v.isLt, by rw [setDig_enc2 x y z v.val v.isLt]; exact h⟩

theorem tbX3 {n : Nat} (w : Nat) (x y z : Fin n) :
    (maskOf (n ^ 3) fun t => (List.range n).any fun v => w.testBit (setDig n t 3 v)).testBit
      (enc n x y z) = true ↔ ∃ v : Fin n, w.testBit (enc n x y v) = true := by
  rw [tbM]
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc3 x y z v hv] at h
    exact ⟨⟨v, hv⟩, h⟩
  · rintro ⟨v, h⟩
    exact ⟨v.val, v.isLt, by rw [setDig_enc3 x y z v.val v.isLt]; exact h⟩

theorem g1 (n m : Nat) (s : List Nat) : getRel (R n m s) 1 = evalRule n 3 m s (R n m s) (.prev 45) :=
  round_get n 3 m s rules 0 _ rfl rfl

theorem b1 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 1 x y z = true ↔ (getRel s 45).testBit (enc n x y z) = true := by
  unfold B; rw [g1]; exact Iff.rfl

theorem g2 (n m : Nat) (s : List Nat) : getRel (R n m s) 2 = evalRule n 3 m s (R n m s) (.prev 62) :=
  round_get n 3 m s rules 1 _ rfl rfl

theorem b2 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 2 x y z = true ↔ (getRel s 62).testBit (enc n x y z) = true := by
  unfold B; rw [g2]; exact Iff.rfl

theorem g3 (n m : Nat) (s : List Nat) : getRel (R n m s) 3 = evalRule n 3 m s (R n m s) (.prev 80) :=
  round_get n 3 m s rules 2 _ rfl rfl

theorem b3 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 3 x y z = true ↔ (getRel s 80).testBit (enc n x y z) = true := by
  unfold B; rw [g3]; exact Iff.rfl

theorem g4 (n m : Nat) (s : List Nat) : getRel (R n m s) 4 = evalRule n 3 m s (R n m s) (.prev 44) :=
  round_get n 3 m s rules 3 _ rfl rfl

theorem b4 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 4 x y z = true ↔ (getRel s 44).testBit (enc n x y z) = true := by
  unfold B; rw [g4]; exact Iff.rfl

theorem g5 (n m : Nat) (s : List Nat) : getRel (R n m s) 5 = evalRule n 3 m s (R n m s) (.eq 1 2) :=
  round_get n 3 m s rules 4 _ rfl rfl

theorem b5 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 5 x y z = true ↔ x = y := by
  unfold B; rw [g5]; simp only [evalRule]; rw [tbM]; simp only [dig_enc1, dig_enc2, dig_enc3, beq_iff_eq, Fin.val_inj]

theorem g6 (n m : Nat) (s : List Nat) : getRel (R n m s) 6 = evalRule n 3 m s (R n m s) (.eq 1 3) :=
  round_get n 3 m s rules 5 _ rfl rfl

theorem b6 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 6 x y z = true ↔ x = z := by
  unfold B; rw [g6]; simp only [evalRule]; rw [tbM]; simp only [dig_enc1, dig_enc2, dig_enc3, beq_iff_eq, Fin.val_inj]

theorem g7 (n m : Nat) (s : List Nat) : getRel (R n m s) 7 = evalRule n 3 m s (R n m s) (.eq 2 3) :=
  round_get n 3 m s rules 6 _ rfl rfl

theorem b7 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 7 x y z = true ↔ y = z := by
  unfold B; rw [g7]; simp only [evalRule]; rw [tbM]; simp only [dig_enc1, dig_enc2, dig_enc3, beq_iff_eq, Fin.val_inj]

theorem g8 (n m : Nat) (s : List Nat) : getRel (R n m s) 8 = evalRule n 3 m s (R n m s) (.lt 2 1) :=
  round_get n 3 m s rules 7 _ rfl rfl

theorem b8 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 8 x y z = true ↔ y.val < x.val := by
  unfold B; rw [g8]; simp only [evalRule]; rw [tbM]; simp only [dig_enc1, dig_enc2, dig_enc3, decide_eq_true_eq]

theorem g9 (n m : Nat) (s : List Nat) : getRel (R n m s) 9 = evalRule n 3 m s (R n m s) (.E 1 2) :=
  round_get n 3 m s rules 8 _ rfl rfl

theorem b9 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 9 x y z = true ↔ adj m x.val y.val = true := by
  unfold B; rw [g9]; simp only [evalRule]; rw [tbM]; simp only [dig_enc1, dig_enc2, dig_enc3]

theorem g10 (n m : Nat) (s : List Nat) : getRel (R n m s) 10 = evalRule n 3 m s (R n m s) (.and 5 1) :=
  round_get n 3 m s rules 9 _ rfl rfl

theorem b10 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 10 x y z = true ↔ (B n m s 5 x y z = true ∧ B n m s 1 x y z = true) := by
  unfold B; rw [g10]; simp only [evalRule]; exact tbA _ _ _

theorem g11 (n m : Nat) (s : List Nat) : getRel (R n m s) 11 = evalRule n 3 m s (R n m s) (.ex 1 10) :=
  round_get n 3 m s rules 10 _ rfl rfl

theorem b11 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 11 x y z = true ↔ ∃ v : Fin n, B n m s 10 v y z = true := by
  unfold B; rw [g11]; simp only [evalRule]; exact tbX1 _ _ _ _

theorem g12 (n m : Nat) (s : List Nat) : getRel (R n m s) 12 = evalRule n 3 m s (R n m s) (.not 1) :=
  round_get n 3 m s rules 11 _ rfl rfl

theorem b12 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 12 x y z = true ↔ ¬ B n m s 1 x y z = true := by
  unfold B; rw [g12]; simp only [evalRule]; exact tbN _ _ _ _

theorem g13 (n m : Nat) (s : List Nat) : getRel (R n m s) 13 = evalRule n 3 m s (R n m s) (.not 11) :=
  round_get n 3 m s rules 12 _ rfl rfl

theorem b13 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 13 x y z = true ↔ ¬ B n m s 11 x y z = true := by
  unfold B; rw [g13]; simp only [evalRule]; exact tbN _ _ _ _

theorem g14 (n m : Nat) (s : List Nat) : getRel (R n m s) 14 = evalRule n 3 m s (R n m s) (.and 8 13) :=
  round_get n 3 m s rules 13 _ rfl rfl

theorem b14 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 14 x y z = true ↔ (B n m s 8 x y z = true ∧ B n m s 13 x y z = true) := by
  unfold B; rw [g14]; simp only [evalRule]; exact tbA _ _ _

theorem g15 (n m : Nat) (s : List Nat) : getRel (R n m s) 15 = evalRule n 3 m s (R n m s) (.ex 2 14) :=
  round_get n 3 m s rules 14 _ rfl rfl

theorem b15 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 15 x y z = true ↔ ∃ v : Fin n, B n m s 14 x v z = true := by
  unfold B; rw [g15]; simp only [evalRule]; exact tbX2 _ _ _ _

theorem g16 (n m : Nat) (s : List Nat) : getRel (R n m s) 16 = evalRule n 3 m s (R n m s) (.not 15) :=
  round_get n 3 m s rules 15 _ rfl rfl

theorem b16 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 16 x y z = true ↔ ¬ B n m s 15 x y z = true := by
  unfold B; rw [g16]; simp only [evalRule]; exact tbN _ _ _ _

theorem g17 (n m : Nat) (s : List Nat) : getRel (R n m s) 17 = evalRule n 3 m s (R n m s) (.and 12 16) :=
  round_get n 3 m s rules 16 _ rfl rfl

theorem b17 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 17 x y z = true ↔ (B n m s 12 x y z = true ∧ B n m s 16 x y z = true) := by
  unfold B; rw [g17]; simp only [evalRule]; exact tbA _ _ _

theorem g18 (n m : Nat) (s : List Nat) : getRel (R n m s) 18 = evalRule n 3 m s (R n m s) (.and 5 17) :=
  round_get n 3 m s rules 17 _ rfl rfl

theorem b18 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 18 x y z = true ↔ (B n m s 5 x y z = true ∧ B n m s 17 x y z = true) := by
  unfold B; rw [g18]; simp only [evalRule]; exact tbA _ _ _

theorem g19 (n m : Nat) (s : List Nat) : getRel (R n m s) 19 = evalRule n 3 m s (R n m s) (.ex 1 18) :=
  round_get n 3 m s rules 18 _ rfl rfl

theorem b19 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 19 x y z = true ↔ ∃ v : Fin n, B n m s 18 v y z = true := by
  unfold B; rw [g19]; simp only [evalRule]; exact tbX1 _ _ _ _

theorem g20 (n m : Nat) (s : List Nat) : getRel (R n m s) 20 = evalRule n 3 m s (R n m s) (.and 19 9) :=
  round_get n 3 m s rules 19 _ rfl rfl

theorem b20 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 20 x y z = true ↔ (B n m s 19 x y z = true ∧ B n m s 9 x y z = true) := by
  unfold B; rw [g20]; simp only [evalRule]; exact tbA _ _ _

theorem g21 (n m : Nat) (s : List Nat) : getRel (R n m s) 21 = evalRule n 3 m s (R n m s) (.ex 2 20) :=
  round_get n 3 m s rules 20 _ rfl rfl

theorem b21 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 21 x y z = true ↔ ∃ v : Fin n, B n m s 20 x v z = true := by
  unfold B; rw [g21]; simp only [evalRule]; exact tbX2 _ _ _ _

theorem g22 (n m : Nat) (s : List Nat) : getRel (R n m s) 22 = evalRule n 3 m s (R n m s) (.and 1 21) :=
  round_get n 3 m s rules 21 _ rfl rfl

theorem b22 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 22 x y z = true ↔ (B n m s 1 x y z = true ∧ B n m s 21 x y z = true) := by
  unfold B; rw [g22]; simp only [evalRule]; exact tbA _ _ _

theorem g23 (n m : Nat) (s : List Nat) : getRel (R n m s) 23 = evalRule n 3 m s (R n m s) (.and 5 22) :=
  round_get n 3 m s rules 22 _ rfl rfl

theorem b23 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 23 x y z = true ↔ (B n m s 5 x y z = true ∧ B n m s 22 x y z = true) := by
  unfold B; rw [g23]; simp only [evalRule]; exact tbA _ _ _

theorem g24 (n m : Nat) (s : List Nat) : getRel (R n m s) 24 = evalRule n 3 m s (R n m s) (.ex 1 23) :=
  round_get n 3 m s rules 23 _ rfl rfl

theorem b24 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 24 x y z = true ↔ ∃ v : Fin n, B n m s 23 v y z = true := by
  unfold B; rw [g24]; simp only [evalRule]; exact tbX1 _ _ _ _

theorem g25 (n m : Nat) (s : List Nat) : getRel (R n m s) 25 = evalRule n 3 m s (R n m s) (.and 6 22) :=
  round_get n 3 m s rules 24 _ rfl rfl

theorem b25 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 25 x y z = true ↔ (B n m s 6 x y z = true ∧ B n m s 22 x y z = true) := by
  unfold B; rw [g25]; simp only [evalRule]; exact tbA _ _ _

theorem g26 (n m : Nat) (s : List Nat) : getRel (R n m s) 26 = evalRule n 3 m s (R n m s) (.ex 1 25) :=
  round_get n 3 m s rules 25 _ rfl rfl

theorem b26 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 26 x y z = true ↔ ∃ v : Fin n, B n m s 25 v y z = true := by
  unfold B; rw [g26]; simp only [evalRule]; exact tbX1 _ _ _ _

theorem g27 (n m : Nat) (s : List Nat) : getRel (R n m s) 27 = evalRule n 3 m s (R n m s) (.and 7 2) :=
  round_get n 3 m s rules 26 _ rfl rfl

theorem b27 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 27 x y z = true ↔ (B n m s 7 x y z = true ∧ B n m s 2 x y z = true) := by
  unfold B; rw [g27]; simp only [evalRule]; exact tbA _ _ _

theorem g28 (n m : Nat) (s : List Nat) : getRel (R n m s) 28 = evalRule n 3 m s (R n m s) (.ex 2 27) :=
  round_get n 3 m s rules 27 _ rfl rfl

theorem b28 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 28 x y z = true ↔ ∃ v : Fin n, B n m s 27 x v z = true := by
  unfold B; rw [g28]; simp only [evalRule]; exact tbX2 _ _ _ _

theorem g29 (n m : Nat) (s : List Nat) : getRel (R n m s) 29 = evalRule n 3 m s (R n m s) (.and 5 28) :=
  round_get n 3 m s rules 28 _ rfl rfl

theorem b29 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 29 x y z = true ↔ (B n m s 5 x y z = true ∧ B n m s 28 x y z = true) := by
  unfold B; rw [g29]; simp only [evalRule]; exact tbA _ _ _

theorem g30 (n m : Nat) (s : List Nat) : getRel (R n m s) 30 = evalRule n 3 m s (R n m s) (.ex 1 29) :=
  round_get n 3 m s rules 29 _ rfl rfl

theorem b30 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 30 x y z = true ↔ ∃ v : Fin n, B n m s 29 v y z = true := by
  unfold B; rw [g30]; simp only [evalRule]; exact tbX1 _ _ _ _

theorem g31 (n m : Nat) (s : List Nat) : getRel (R n m s) 31 = evalRule n 3 m s (R n m s) (.and 7 3) :=
  round_get n 3 m s rules 30 _ rfl rfl

theorem b31 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 31 x y z = true ↔ (B n m s 7 x y z = true ∧ B n m s 3 x y z = true) := by
  unfold B; rw [g31]; simp only [evalRule]; exact tbA _ _ _

theorem g32 (n m : Nat) (s : List Nat) : getRel (R n m s) 32 = evalRule n 3 m s (R n m s) (.ex 2 31) :=
  round_get n 3 m s rules 31 _ rfl rfl

theorem b32 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 32 x y z = true ↔ ∃ v : Fin n, B n m s 31 x v z = true := by
  unfold B; rw [g32]; simp only [evalRule]; exact tbX2 _ _ _ _

theorem g33 (n m : Nat) (s : List Nat) : getRel (R n m s) 33 = evalRule n 3 m s (R n m s) (.not 2) :=
  round_get n 3 m s rules 32 _ rfl rfl

theorem b33 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 33 x y z = true ↔ ¬ B n m s 2 x y z = true := by
  unfold B; rw [g33]; simp only [evalRule]; exact tbN _ _ _ _

theorem g34 (n m : Nat) (s : List Nat) : getRel (R n m s) 34 = evalRule n 3 m s (R n m s) (.not 28) :=
  round_get n 3 m s rules 33 _ rfl rfl

theorem b34 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 34 x y z = true ↔ ¬ B n m s 28 x y z = true := by
  unfold B; rw [g34]; simp only [evalRule]; exact tbN _ _ _ _

theorem g35 (n m : Nat) (s : List Nat) : getRel (R n m s) 35 = evalRule n 3 m s (R n m s) (.not 30) :=
  round_get n 3 m s rules 34 _ rfl rfl

theorem b35 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 35 x y z = true ↔ ¬ B n m s 30 x y z = true := by
  unfold B; rw [g35]; simp only [evalRule]; exact tbN _ _ _ _

theorem g36 (n m : Nat) (s : List Nat) : getRel (R n m s) 36 = evalRule n 3 m s (R n m s) (.and 24 26) :=
  round_get n 3 m s rules 35 _ rfl rfl

theorem b36 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 36 x y z = true ↔ (B n m s 24 x y z = true ∧ B n m s 26 x y z = true) := by
  unfold B; rw [g36]; simp only [evalRule]; exact tbA _ _ _

theorem g37 (n m : Nat) (s : List Nat) : getRel (R n m s) 37 = evalRule n 3 m s (R n m s) (.and 34 35) :=
  round_get n 3 m s rules 36 _ rfl rfl

theorem b37 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 37 x y z = true ↔ (B n m s 34 x y z = true ∧ B n m s 35 x y z = true) := by
  unfold B; rw [g37]; simp only [evalRule]; exact tbA _ _ _

theorem g38 (n m : Nat) (s : List Nat) : getRel (R n m s) 38 = evalRule n 3 m s (R n m s) (.and 33 37) :=
  round_get n 3 m s rules 37 _ rfl rfl

theorem b38 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 38 x y z = true ↔ (B n m s 33 x y z = true ∧ B n m s 37 x y z = true) := by
  unfold B; rw [g38]; simp only [evalRule]; exact tbA _ _ _

theorem g39 (n m : Nat) (s : List Nat) : getRel (R n m s) 39 = evalRule n 3 m s (R n m s) (.and 36 38) :=
  round_get n 3 m s rules 38 _ rfl rfl

theorem b39 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 39 x y z = true ↔ (B n m s 36 x y z = true ∧ B n m s 38 x y z = true) := by
  unfold B; rw [g39]; simp only [evalRule]; exact tbA _ _ _

theorem g40 (n m : Nat) (s : List Nat) : getRel (R n m s) 40 = evalRule n 3 m s (R n m s) (.and 22 39) :=
  round_get n 3 m s rules 39 _ rfl rfl

theorem b40 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 40 x y z = true ↔ (B n m s 22 x y z = true ∧ B n m s 39 x y z = true) := by
  unfold B; rw [g40]; simp only [evalRule]; exact tbA _ _ _

theorem g41 (n m : Nat) (s : List Nat) : getRel (R n m s) 41 = evalRule n 3 m s (R n m s) (.ex 3 40) :=
  round_get n 3 m s rules 40 _ rfl rfl

theorem b41 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 41 x y z = true ↔ ∃ v : Fin n, B n m s 40 x y v = true := by
  unfold B; rw [g41]; simp only [evalRule]; exact tbX3 _ _ _ _

theorem g42 (n m : Nat) (s : List Nat) : getRel (R n m s) 42 = evalRule n 3 m s (R n m s) (.ex 2 41) :=
  round_get n 3 m s rules 41 _ rfl rfl

theorem b42 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 42 x y z = true ↔ ∃ v : Fin n, B n m s 41 x v z = true := by
  unfold B; rw [g42]; simp only [evalRule]; exact tbX2 _ _ _ _

theorem g43 (n m : Nat) (s : List Nat) : getRel (R n m s) 43 = evalRule n 3 m s (R n m s) (.ex 1 42) :=
  round_get n 3 m s rules 42 _ rfl rfl

theorem b43 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 43 x y z = true ↔ ∃ v : Fin n, B n m s 42 v y z = true := by
  unfold B; rw [g43]; simp only [evalRule]; exact tbX1 _ _ _ _

theorem g44 (n m : Nat) (s : List Nat) : getRel (R n m s) 44 = evalRule n 3 m s (R n m s) (.or 4 43) :=
  round_get n 3 m s rules 43 _ rfl rfl

theorem b44 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 44 x y z = true ↔ (B n m s 4 x y z = true ∨ B n m s 43 x y z = true) := by
  unfold B; rw [g44]; simp only [evalRule]; exact tbO _ _ _

theorem g45 (n m : Nat) (s : List Nat) : getRel (R n m s) 45 = evalRule n 3 m s (R n m s) (.or 1 17) :=
  round_get n 3 m s rules 44 _ rfl rfl

theorem b45 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 45 x y z = true ↔ (B n m s 1 x y z = true ∨ B n m s 17 x y z = true) := by
  unfold B; rw [g45]; simp only [evalRule]; exact tbO _ _ _

theorem g46 (n m : Nat) (s : List Nat) : getRel (R n m s) 46 = evalRule n 3 m s (R n m s) (.and 1 11) :=
  round_get n 3 m s rules 45 _ rfl rfl

theorem b46 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 46 x y z = true ↔ (B n m s 1 x y z = true ∧ B n m s 11 x y z = true) := by
  unfold B; rw [g46]; simp only [evalRule]; exact tbA _ _ _

theorem g47 (n m : Nat) (s : List Nat) : getRel (R n m s) 47 = evalRule n 3 m s (R n m s) (.and 46 2) :=
  round_get n 3 m s rules 46 _ rfl rfl

theorem b47 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 47 x y z = true ↔ (B n m s 46 x y z = true ∧ B n m s 2 x y z = true) := by
  unfold B; rw [g47]; simp only [evalRule]; exact tbA _ _ _

theorem g48 (n m : Nat) (s : List Nat) : getRel (R n m s) 48 = evalRule n 3 m s (R n m s) (.and 5 17) :=
  round_get n 3 m s rules 47 _ rfl rfl

theorem b48 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 48 x y z = true ↔ (B n m s 5 x y z = true ∧ B n m s 17 x y z = true) := by
  unfold B; rw [g48]; simp only [evalRule]; exact tbA _ _ _

theorem g49 (n m : Nat) (s : List Nat) : getRel (R n m s) 49 = evalRule n 3 m s (R n m s) (.not 32) :=
  round_get n 3 m s rules 48 _ rfl rfl

theorem b49 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 49 x y z = true ↔ ¬ B n m s 32 x y z = true := by
  unfold B; rw [g49]; simp only [evalRule]; exact tbN _ _ _ _

theorem g50 (n m : Nat) (s : List Nat) : getRel (R n m s) 50 = evalRule n 3 m s (R n m s) (.and 26 49) :=
  round_get n 3 m s rules 49 _ rfl rfl

theorem b50 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 50 x y z = true ↔ (B n m s 26 x y z = true ∧ B n m s 49 x y z = true) := by
  unfold B; rw [g50]; simp only [evalRule]; exact tbA _ _ _

theorem g51 (n m : Nat) (s : List Nat) : getRel (R n m s) 51 = evalRule n 3 m s (R n m s) (.ex 3 50) :=
  round_get n 3 m s rules 50 _ rfl rfl

theorem b51 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 51 x y z = true ↔ ∃ v : Fin n, B n m s 50 x y v = true := by
  unfold B; rw [g51]; simp only [evalRule]; exact tbX3 _ _ _ _

theorem g52 (n m : Nat) (s : List Nat) : getRel (R n m s) 52 = evalRule n 3 m s (R n m s) (.not 22) :=
  round_get n 3 m s rules 51 _ rfl rfl

theorem b52 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 52 x y z = true ↔ ¬ B n m s 22 x y z = true := by
  unfold B; rw [g52]; simp only [evalRule]; exact tbN _ _ _ _

theorem g53 (n m : Nat) (s : List Nat) : getRel (R n m s) 53 = evalRule n 3 m s (R n m s) (.and 1 52) :=
  round_get n 3 m s rules 52 _ rfl rfl

theorem b53 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 53 x y z = true ↔ (B n m s 1 x y z = true ∧ B n m s 52 x y z = true) := by
  unfold B; rw [g53]; simp only [evalRule]; exact tbA _ _ _

theorem g54 (n m : Nat) (s : List Nat) : getRel (R n m s) 54 = evalRule n 3 m s (R n m s) (.not 51) :=
  round_get n 3 m s rules 53 _ rfl rfl

theorem b54 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 54 x y z = true ↔ ¬ B n m s 51 x y z = true := by
  unfold B; rw [g54]; simp only [evalRule]; exact tbN _ _ _ _

theorem g55 (n m : Nat) (s : List Nat) : getRel (R n m s) 55 = evalRule n 3 m s (R n m s) (.and 53 54) :=
  round_get n 3 m s rules 54 _ rfl rfl

theorem b55 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 55 x y z = true ↔ (B n m s 53 x y z = true ∧ B n m s 54 x y z = true) := by
  unfold B; rw [g55]; simp only [evalRule]; exact tbA _ _ _

theorem g56 (n m : Nat) (s : List Nat) : getRel (R n m s) 56 = evalRule n 3 m s (R n m s) (.and 5 55) :=
  round_get n 3 m s rules 55 _ rfl rfl

theorem b56 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 56 x y z = true ↔ (B n m s 5 x y z = true ∧ B n m s 55 x y z = true) := by
  unfold B; rw [g56]; simp only [evalRule]; exact tbA _ _ _

theorem g57 (n m : Nat) (s : List Nat) : getRel (R n m s) 57 = evalRule n 3 m s (R n m s) (.ex 1 56) :=
  round_get n 3 m s rules 56 _ rfl rfl

theorem b57 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 57 x y z = true ↔ ∃ v : Fin n, B n m s 56 v y z = true := by
  unfold B; rw [g57]; simp only [evalRule]; exact tbX1 _ _ _ _

theorem g58 (n m : Nat) (s : List Nat) : getRel (R n m s) 58 = evalRule n 3 m s (R n m s) (.or 47 48) :=
  round_get n 3 m s rules 57 _ rfl rfl

theorem b58 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 58 x y z = true ↔ (B n m s 47 x y z = true ∨ B n m s 48 x y z = true) := by
  unfold B; rw [g58]; simp only [evalRule]; exact tbO _ _ _

theorem g59 (n m : Nat) (s : List Nat) : getRel (R n m s) 59 = evalRule n 3 m s (R n m s) (.and 55 19) :=
  round_get n 3 m s rules 58 _ rfl rfl

theorem b59 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 59 x y z = true ↔ (B n m s 55 x y z = true ∧ B n m s 19 x y z = true) := by
  unfold B; rw [g59]; simp only [evalRule]; exact tbA _ _ _

theorem g60 (n m : Nat) (s : List Nat) : getRel (R n m s) 60 = evalRule n 3 m s (R n m s) (.and 17 57) :=
  round_get n 3 m s rules 59 _ rfl rfl

theorem b60 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 60 x y z = true ↔ (B n m s 17 x y z = true ∧ B n m s 57 x y z = true) := by
  unfold B; rw [g60]; simp only [evalRule]; exact tbA _ _ _

theorem g61 (n m : Nat) (s : List Nat) : getRel (R n m s) 61 = evalRule n 3 m s (R n m s) (.or 59 60) :=
  round_get n 3 m s rules 60 _ rfl rfl

theorem b61 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 61 x y z = true ↔ (B n m s 59 x y z = true ∨ B n m s 60 x y z = true) := by
  unfold B; rw [g61]; simp only [evalRule]; exact tbO _ _ _

theorem g62 (n m : Nat) (s : List Nat) : getRel (R n m s) 62 = evalRule n 3 m s (R n m s) (.or 58 61) :=
  round_get n 3 m s rules 61 _ rfl rfl

theorem b62 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 62 x y z = true ↔ (B n m s 58 x y z = true ∨ B n m s 61 x y z = true) := by
  unfold B; rw [g62]; simp only [evalRule]; exact tbO _ _ _

theorem g63 (n m : Nat) (s : List Nat) : getRel (R n m s) 63 = evalRule n 3 m s (R n m s) (.and 22 24) :=
  round_get n 3 m s rules 62 _ rfl rfl

theorem b63 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 63 x y z = true ↔ (B n m s 22 x y z = true ∧ B n m s 24 x y z = true) := by
  unfold B; rw [g63]; simp only [evalRule]; exact tbA _ _ _

theorem g64 (n m : Nat) (s : List Nat) : getRel (R n m s) 64 = evalRule n 3 m s (R n m s) (.and 26 34) :=
  round_get n 3 m s rules 63 _ rfl rfl

theorem b64 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 64 x y z = true ↔ (B n m s 26 x y z = true ∧ B n m s 34 x y z = true) := by
  unfold B; rw [g64]; simp only [evalRule]; exact tbA _ _ _

theorem g65 (n m : Nat) (s : List Nat) : getRel (R n m s) 65 = evalRule n 3 m s (R n m s) (.and 64 35) :=
  round_get n 3 m s rules 64 _ rfl rfl

theorem b65 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 65 x y z = true ↔ (B n m s 64 x y z = true ∧ B n m s 35 x y z = true) := by
  unfold B; rw [g65]; simp only [evalRule]; exact tbA _ _ _

theorem g66 (n m : Nat) (s : List Nat) : getRel (R n m s) 66 = evalRule n 3 m s (R n m s) (.ex 3 65) :=
  round_get n 3 m s rules 65 _ rfl rfl

theorem b66 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 66 x y z = true ↔ ∃ v : Fin n, B n m s 65 x y v = true := by
  unfold B; rw [g66]; simp only [evalRule]; exact tbX3 _ _ _ _

theorem g67 (n m : Nat) (s : List Nat) : getRel (R n m s) 67 = evalRule n 3 m s (R n m s) (.and 63 66) :=
  round_get n 3 m s rules 66 _ rfl rfl

theorem b67 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 67 x y z = true ↔ (B n m s 63 x y z = true ∧ B n m s 66 x y z = true) := by
  unfold B; rw [g67]; simp only [evalRule]; exact tbA _ _ _

theorem g68 (n m : Nat) (s : List Nat) : getRel (R n m s) 68 = evalRule n 3 m s (R n m s) (.and 46 3) :=
  round_get n 3 m s rules 67 _ rfl rfl

theorem b68 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 68 x y z = true ↔ (B n m s 46 x y z = true ∧ B n m s 3 x y z = true) := by
  unfold B; rw [g68]; simp only [evalRule]; exact tbA _ _ _

theorem g69 (n m : Nat) (s : List Nat) : getRel (R n m s) 69 = evalRule n 3 m s (R n m s) (.not 67) :=
  round_get n 3 m s rules 68 _ rfl rfl

theorem b69 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 69 x y z = true ↔ ¬ B n m s 67 x y z = true := by
  unfold B; rw [g69]; simp only [evalRule]; exact tbN _ _ _ _

theorem g70 (n m : Nat) (s : List Nat) : getRel (R n m s) 70 = evalRule n 3 m s (R n m s) (.and 68 69) :=
  round_get n 3 m s rules 69 _ rfl rfl

theorem b70 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 70 x y z = true ↔ (B n m s 68 x y z = true ∧ B n m s 69 x y z = true) := by
  unfold B; rw [g70]; simp only [evalRule]; exact tbA _ _ _

theorem g71 (n m : Nat) (s : List Nat) : getRel (R n m s) 71 = evalRule n 3 m s (R n m s) (.ex 3 39) :=
  round_get n 3 m s rules 70 _ rfl rfl

theorem b71 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 71 x y z = true ↔ ∃ v : Fin n, B n m s 39 x y v = true := by
  unfold B; rw [g71]; simp only [evalRule]; exact tbX3 _ _ _ _

theorem g72 (n m : Nat) (s : List Nat) : getRel (R n m s) 72 = evalRule n 3 m s (R n m s) (.ex 2 71) :=
  round_get n 3 m s rules 71 _ rfl rfl

theorem b72 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 72 x y z = true ↔ ∃ v : Fin n, B n m s 71 x v z = true := by
  unfold B; rw [g72]; simp only [evalRule]; exact tbX2 _ _ _ _

theorem g73 (n m : Nat) (s : List Nat) : getRel (R n m s) 73 = evalRule n 3 m s (R n m s) (.not 72) :=
  round_get n 3 m s rules 72 _ rfl rfl

theorem b73 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 73 x y z = true ↔ ¬ B n m s 72 x y z = true := by
  unfold B; rw [g73]; simp only [evalRule]; exact tbN _ _ _ _

theorem g74 (n m : Nat) (s : List Nat) : getRel (R n m s) 74 = evalRule n 3 m s (R n m s) (.and 1 73) :=
  round_get n 3 m s rules 73 _ rfl rfl

theorem b74 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 74 x y z = true ↔ (B n m s 1 x y z = true ∧ B n m s 73 x y z = true) := by
  unfold B; rw [g74]; simp only [evalRule]; exact tbA _ _ _

theorem g75 (n m : Nat) (s : List Nat) : getRel (R n m s) 75 = evalRule n 3 m s (R n m s) (.and 5 74) :=
  round_get n 3 m s rules 74 _ rfl rfl

theorem b75 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 75 x y z = true ↔ (B n m s 5 x y z = true ∧ B n m s 74 x y z = true) := by
  unfold B; rw [g75]; simp only [evalRule]; exact tbA _ _ _

theorem g76 (n m : Nat) (s : List Nat) : getRel (R n m s) 76 = evalRule n 3 m s (R n m s) (.ex 1 75) :=
  round_get n 3 m s rules 75 _ rfl rfl

theorem b76 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 76 x y z = true ↔ ∃ v : Fin n, B n m s 75 v y z = true := by
  unfold B; rw [g76]; simp only [evalRule]; exact tbX1 _ _ _ _

theorem g77 (n m : Nat) (s : List Nat) : getRel (R n m s) 77 = evalRule n 3 m s (R n m s) (.and 74 19) :=
  round_get n 3 m s rules 76 _ rfl rfl

theorem b77 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 77 x y z = true ↔ (B n m s 74 x y z = true ∧ B n m s 19 x y z = true) := by
  unfold B; rw [g77]; simp only [evalRule]; exact tbA _ _ _

theorem g78 (n m : Nat) (s : List Nat) : getRel (R n m s) 78 = evalRule n 3 m s (R n m s) (.and 17 76) :=
  round_get n 3 m s rules 77 _ rfl rfl

theorem b78 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 78 x y z = true ↔ (B n m s 17 x y z = true ∧ B n m s 76 x y z = true) := by
  unfold B; rw [g78]; simp only [evalRule]; exact tbA _ _ _

theorem g79 (n m : Nat) (s : List Nat) : getRel (R n m s) 79 = evalRule n 3 m s (R n m s) (.or 77 78) :=
  round_get n 3 m s rules 78 _ rfl rfl

theorem b79 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 79 x y z = true ↔ (B n m s 77 x y z = true ∨ B n m s 78 x y z = true) := by
  unfold B; rw [g79]; simp only [evalRule]; exact tbO _ _ _

theorem g80 (n m : Nat) (s : List Nat) : getRel (R n m s) 80 = evalRule n 3 m s (R n m s) (.or 70 79) :=
  round_get n 3 m s rules 79 _ rfl rfl

theorem b80 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 80 x y z = true ↔ (B n m s 70 x y z = true ∨ B n m s 79 x y z = true) := by
  unfold B; rw [g80]; simp only [evalRule]; exact tbO _ _ _

theorem g81 (n m : Nat) (s : List Nat) : getRel (R n m s) 81 = evalRule n 3 m s (R n m s) (.not 44) :=
  round_get n 3 m s rules 80 _ rfl rfl

theorem b81 (n m : Nat) (s : List Nat) (x y z : Fin n) :
    B n m s 81 x y z = true ↔ ¬ B n m s 44 x y z = true := by
  unfold B; rw [g81]; simp only [evalRule]; exact tbN _ _ _ _

def Ad (k n m : Nat) (x : Fin n) : Prop :=
  x.val < min k n ∧ ∃ v : Fin n, v.val = k ∧ adj m x.val v.val = true

def Inv (n m : Nat) (col : Nat → Nat) (k : Nat) (s : List Nat) : Prop :=
  (∀ x y z : Fin n, (getRel s 45).testBit (enc n x y z) = true ↔ x.val < min k n) ∧
  getRel s 44 = 0 ∧
  (∀ x y z : Fin n, x.val < min k n → y.val < min k n → col x.val = col y.val →
    (getRel s 62).testBit (enc n x y z) = true) ∧
  (∀ x y z : Fin n, x.val < min k n → y.val < min k n → col x.val ≠ col y.val →
    (getRel s 80).testBit (enc n x y z) = true) ∧
  (1 ≤ k → getRel s 81 = 2 ^ (n ^ 3) - 1)

theorem pig (a b c d : Nat) (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : False := by
  omega

theorem decomp {n : Nat} (t : Nat) (ht : t < n ^ 3) : ∃ x y z : Fin n, enc n x y z = t := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  have h3 : t / n / n < n := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hn)]
    have e : n * (n * n) = n ^ 3 := by ring
    rw [e]; exact ht
  refine ⟨⟨t % n, Nat.mod_lt _ hn⟩, ⟨t / n % n, Nat.mod_lt _ hn⟩, ⟨t / n / n, h3⟩, ?_⟩
  unfold enc
  simp only
  have h1 := Nat.mod_add_div t n
  have h2 := Nat.mod_add_div (t / n) n
  conv_rhs => rw [← h1, ← h2]
  ring

theorem zero_of_mask {n : Nat} (w : Nat) (p : Nat → Bool) (hw : w = maskOf (n ^ 3) p)
    (h : ∀ x y z : Fin n, ¬ w.testBit (enc n x y z) = true) : w = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.zero_testBit]
  by_cases ht : t < n ^ 3
  · obtain ⟨x, y, z, rfl⟩ := decomp t ht
    have := h x y z
    simpa using this
  · rw [hw, testBit_maskOf]
    simp [ht]

theorem step (n m : Nat) (col : Nat → Nat) (hc3 : ∀ u, col u < 3)
    (hcol : ∀ u v : Fin n, adj m u.val v.val = true → col u.val ≠ col v.val)
    (k : Nat) (s : List Nat) (h : Inv n m col k s) : Inv n m col (k + 1) (R n m s) := by
  obtain ⟨hV, hK, hS, hD, -⟩ := h
  have hSc : ∀ x y z : Fin n, x.val < min k n → y.val < min k n →
      ¬ (getRel s 62).testBit (enc n x y z) = true → col x.val ≠ col y.val :=
    fun x y z hx hy hn he => hn (hS x y z hx hy he)
  have adk : ∀ x : Fin n, Ad k n m x → col x.val ≠ col k := by
    rintro x ⟨_, v, hv, ha⟩
    have := hcol x v ha
    rwa [hv] at this
  have f1 : ∀ x y z : Fin n, B n m s 1 x y z = true ↔ x.val < min k n :=
    fun x y z => (b1 n m s x y z).trans (hV x y z)
  have f11 : ∀ x y z : Fin n, B n m s 11 x y z = true ↔ y.val < min k n := by
    intro x y z
    simp only [b11, b10, b5, f1, exists_eq_left]
  have f17 : ∀ x y z : Fin n, B n m s 17 x y z = true ↔ x.val = k := by
    intro x y z
    simp only [b17, b12, b16, b15, b14, b8, b13, f1, f11]
    have hx := x.isLt
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      exact h2 ⟨⟨k, by omega⟩, by show k < x.val; omega, by show ¬ k < min k n; omega⟩
    · intro hx2
      refine ⟨by omega, ?_⟩
      rintro ⟨v, hv1, hv2⟩
      have := v.isLt
      omega
  have f19 : ∀ x y z : Fin n, B n m s 19 x y z = true ↔ y.val = k := by
    intro x y z
    simp only [b19, b18, b5, f17, exists_eq_left]
  have f22 : ∀ x y z : Fin n, B n m s 22 x y z = true ↔ Ad k n m x := by
    intro x y z
    simp only [b22, b21, b20, f19, b9, f1, Ad]
  have f24 : ∀ x y z : Fin n, B n m s 24 x y z = true ↔ Ad k n m y := by
    intro x y z
    simp only [b24, b23, b5, f22, exists_eq_left]
  have f26 : ∀ x y z : Fin n, B n m s 26 x y z = true ↔ Ad k n m z := by
    intro x y z
    simp only [b26, b25, b6, f22, exists_eq_left]
  have f28 : ∀ x y z : Fin n, B n m s 28 x y z = true ↔
      (getRel s 62).testBit (enc n x z z) = true := by
    intro x y z
    simp only [b28, b27, b7, b2, exists_eq_left]
  have f30 : ∀ x y z : Fin n, B n m s 30 x y z = true ↔
      (getRel s 62).testBit (enc n y z z) = true := by
    intro x y z
    simp only [b30, b29, b5, f28, exists_eq_left]
  have f32 : ∀ x y z : Fin n, B n m s 32 x y z = true ↔
      (getRel s 80).testBit (enc n x z z) = true := by
    intro x y z
    simp only [b32, b31, b7, b3, exists_eq_left]
  have f39 : ∀ x y z : Fin n, B n m s 39 x y z = true ↔
      (Ad k n m y ∧ Ad k n m z) ∧ (¬ (getRel s 62).testBit (enc n x y z) = true ∧
        (¬ (getRel s 62).testBit (enc n x z z) = true ∧
          ¬ (getRel s 62).testBit (enc n y z z) = true)) := by
    intro x y z
    simp only [b39, b36, b38, b37, b33, b34, b35, f24, f26, b2, f28, f30]
  have d40 : ∀ x y z : Fin n, ¬ B n m s 40 x y z = true := by
    intro x y z h
    rw [b40, f22, f39] at h
    obtain ⟨hx, ⟨hy, hz⟩, h1, h2, h3⟩ := h
    exact pig (col x.val) (col y.val) (col z.val) (col k) (hc3 _) (hc3 _) (hc3 _) (hc3 _)
      (hSc x y z hx.1 hy.1 h1) (hSc x z z hx.1 hz.1 h2) (adk x hx) (hSc y z z hy.1 hz.1 h3)
      (adk y hy) (adk z hz)
  have h43 : getRel (R n m s) 43 = 0 := by
    apply zero_of_mask _ _ (g43 n m s)
    intro x y z h
    have h' : B n m s 43 x y z = true := h
    rw [b43] at h'
    obtain ⟨a, h'⟩ := h'
    rw [b42] at h'
    obtain ⟨b, h'⟩ := h'
    rw [b41] at h'
    obtain ⟨c, h'⟩ := h'
    exact d40 _ _ _ h'
  have h44 : getRel (R n m s) 44 = 0 := by
    rw [g44]
    simp only [evalRule]
    rw [h43, g4]
    simp only [evalRule]
    rw [hK]
    rfl
  have h81 : getRel (R n m s) 81 = 2 ^ (n ^ 3) - 1 := by
    rw [g81]
    simp only [evalRule]
    rw [h44, Nat.xor_zero]
  have f45 : ∀ x y z : Fin n, B n m s 45 x y z = true ↔ x.val < min (k + 1) n := by
    intro x y z
    simp only [b45, f1, f17]
    have := x.isLt
    constructor
    · rintro (h | h) <;> omega
    · intro h
      by_cases h2 : x.val < min k n
      · exact Or.inl h2
      · exact Or.inr (by omega)
  have f55 : ∀ x y z : Fin n, B n m s 55 x y z = true ↔
      (x.val < min k n ∧ ¬ Ad k n m x) ∧
        ¬ ∃ v : Fin n, Ad k n m v ∧ ¬ (getRel s 80).testBit (enc n x v v) = true := by
    intro x y z
    simp only [b55, b53, b52, b54, b51, b50, b49, f1, f22, f26, f32]
  have gx : ∀ x : Fin n, x.val < min k n → col x.val = col k →
      (x.val < min k n ∧ ¬ Ad k n m x) ∧
        ¬ ∃ v : Fin n, Ad k n m v ∧ ¬ (getRel s 80).testBit (enc n x v v) = true := by
    intro x hx hc
    refine ⟨⟨hx, fun ha => adk x ha hc⟩, ?_⟩
    rintro ⟨v, hv, hnd⟩
    apply hnd
    apply hD x v v hx hv.1
    have := adk v hv
    omega
  have fS : ∀ x y z : Fin n, x.val < min (k + 1) n → y.val < min (k + 1) n →
      col x.val = col y.val → B n m s 62 x y z = true := by
    intro x y z hx hy he
    simp only [b62, b58, b61, b47, b48, b59, b60, b46, b57, b56, f1, f11, b2, b5, f17, f19, f55,
      exists_eq_left]
    have hxn := x.isLt
    have hyn := y.isLt
    rcases (show x.val < min k n ∨ x.val = k by omega) with h1 | h1 <;>
      rcases (show y.val < min k n ∨ y.val = k by omega) with h2 | h2
    · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, hS x y z h1 h2 he⟩)
    · exact Or.inr (Or.inl ⟨gx x h1 (by rw [he, h2]), h2⟩)
    · exact Or.inr (Or.inr ⟨h1, gx y h2 (by rw [← he, h1])⟩)
    · exact Or.inl (Or.inr ⟨Fin.ext (by omega), h1⟩)
  have f67 : ∀ x y z : Fin n, B n m s 67 x y z = true ↔
      (Ad k n m x ∧ Ad k n m y) ∧ ∃ v : Fin n, (Ad k n m v ∧
        ¬ (getRel s 62).testBit (enc n x v v) = true) ∧
          ¬ (getRel s 62).testBit (enc n y v v) = true := by
    intro x y z
    simp only [b67, b63, b66, b65, b64, b35, b34, f22, f24, f26, f28, f30]
  have f74 : ∀ x y z : Fin n, B n m s 74 x y z = true ↔ x.val < min k n ∧
      ¬ ∃ v w : Fin n, (Ad k n m v ∧ Ad k n m w) ∧
        (¬ (getRel s 62).testBit (enc n x v w) = true ∧
          (¬ (getRel s 62).testBit (enc n x w w) = true ∧
            ¬ (getRel s 62).testBit (enc n v w w) = true)) := by
    intro x y z
    simp only [b74, b73, b72, b71, f1, f39]
  have hx' : ∀ x : Fin n, x.val < min k n → col x.val ≠ col k → x.val < min k n ∧
      ¬ ∃ v w : Fin n, (Ad k n m v ∧ Ad k n m w) ∧
        (¬ (getRel s 62).testBit (enc n x v w) = true ∧
          (¬ (getRel s 62).testBit (enc n x w w) = true ∧
            ¬ (getRel s 62).testBit (enc n v w w) = true)) := by
    intro x hx hc
    refine ⟨hx, ?_⟩
    rintro ⟨v, w, ⟨hv, hw⟩, h1, h2, h3⟩
    exact pig (col x.val) (col v.val) (col w.val) (col k) (hc3 _) (hc3 _) (hc3 _) (hc3 _)
      (hSc x v w hx hv.1 h1) (hSc x w w hx hw.1 h2) hc (hSc v w w hv.1 hw.1 h3)
      (adk v hv) (adk w hw)
  have fD : ∀ x y z : Fin n, x.val < min (k + 1) n → y.val < min (k + 1) n →
      col x.val ≠ col y.val → B n m s 80 x y z = true := by
    intro x y z hx hy hne
    simp only [b80, b70, b79, b68, b69, b77, b78, b46, b3, f1, f11, f67, f74, f19, f17, b76, b75,
      b5, exists_eq_left]
    have hxn := x.isLt
    have hyn := y.isLt
    rcases (show x.val < min k n ∨ x.val = k by omega) with h1 | h1 <;>
      rcases (show y.val < min k n ∨ y.val = k by omega) with h2 | h2
    · refine Or.inl ⟨⟨⟨h1, h2⟩, hD x y z h1 h2 hne⟩, ?_⟩
      rintro ⟨⟨ha, hb⟩, v, ⟨hv, h3⟩, h4⟩
      exact pig (col x.val) (col y.val) (col v.val) (col k) (hc3 _) (hc3 _) (hc3 _) (hc3 _)
        hne (hSc x v v h1 hv.1 h3) (adk x ha) (hSc y v v h2 hv.1 h4) (adk y hb) (adk v hv)
    · exact Or.inr (Or.inl ⟨hx' x h1 (by rw [h2] at hne; exact hne), h2⟩)
    · exact Or.inr (Or.inr ⟨h1, hx' y h2 (by rw [h1] at hne; exact Ne.symm hne)⟩)
    · exact absurd (by rw [h1, h2]) hne
  exact ⟨f45, h44, fS, fD, fun _ => h81⟩

theorem iter_inv (n m : Nat) (col : Nat → Nat) (hc3 : ∀ u, col u < 3)
    (hcol : ∀ u v : Fin n, adj m u.val v.val = true → col u.val ≠ col v.val) :
    ∀ (K k : Nat) (s : List Nat), Inv n m col k s → Inv n m col (k + K) (iter n 3 m rules K s) := by
  intro K
  induction K with
  | zero => intro k s h; exact h
  | succ K ih =>
    intro k s h
    have h2 := ih (k + 1) (R n m s) (step n m col hc3 hcol k s h)
    rw [show k + 1 + K = k + (K + 1) by omega] at h2
    exact h2

theorem init_zero (i : Nat) : getRel (rules.map fun _ => 0) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases rules[i - 1]? <;> rfl

theorem inv_init (n m : Nat) (col : Nat → Nat) : Inv n m col 0 (rules.map fun _ => 0) := by
  refine ⟨?_, init_zero 44, ?_, ?_, ?_⟩
  · intro x y z
    rw [init_zero]
    simp
  · intro x y z hx
    omega
  · intro x y z hx
    omega
  · intro h
    omega

theorem len : rules.length = 81 := rfl

theorem main (n m : Nat) (hn : 1 ≤ n) (h3 : threeCol n m = true) : answer n 3 m rules = true := by
  obtain ⟨c, -, hc⟩ := (threeCol_iff n m).mp h3
  have hc3 : ∀ u, dig 3 c (u + 1) < 3 := fun u => Nat.mod_lt _ (by norm_num)
  have hcol : ∀ u v : Fin n, adj m u.val v.val = true →
      dig 3 c (u.val + 1) ≠ dig 3 c (v.val + 1) := by
    intro u v ha he
    have := hc u.val u.isLt v.val v.isLt
    rw [ha, he] at this
    simp at this
  have hI := iter_inv n m (fun u => dig 3 c (u + 1)) hc3 hcol (rules.length * n ^ 3) 0
    (rules.map fun _ => 0) (inv_init n m _)
  have hpos : 1 ≤ 0 + rules.length * n ^ 3 := by
    rw [len]
    have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    omega
  have h81 := hI.2.2.2.2 hpos
  unfold answer
  simp only
  rw [len] at h81 ⊢
  rw [h81]
  simp

end PEqualNP.Outside.L_lib_7457

open PEqualNP.Outside.L_lib_7457 in
theorem PEqualNP.Outside.L_lib_7457 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.prev 62, PEqualNP.UniformTemplate.Rule.prev 80, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 8 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 19 9, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 1 21, PEqualNP.UniformTemplate.Rule.and 5 22, PEqualNP.UniformTemplate.Rule.ex 1 23, PEqualNP.UniformTemplate.Rule.and 6 22, PEqualNP.UniformTemplate.Rule.ex 1 25, PEqualNP.UniformTemplate.Rule.and 7 2, PEqualNP.UniformTemplate.Rule.ex 2 27, PEqualNP.UniformTemplate.Rule.and 5 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.and 7 3, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.not 28, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 24 26, PEqualNP.UniformTemplate.Rule.and 34 35, PEqualNP.UniformTemplate.Rule.and 33 37, PEqualNP.UniformTemplate.Rule.and 36 38, PEqualNP.UniformTemplate.Rule.and 22 39, PEqualNP.UniformTemplate.Rule.ex 3 40, PEqualNP.UniformTemplate.Rule.ex 2 41, PEqualNP.UniformTemplate.Rule.ex 1 42, PEqualNP.UniformTemplate.Rule.or 4 43, PEqualNP.UniformTemplate.Rule.or 1 17, PEqualNP.UniformTemplate.Rule.and 1 11, PEqualNP.UniformTemplate.Rule.and 46 2, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.and 26 49, PEqualNP.UniformTemplate.Rule.ex 3 50, PEqualNP.UniformTemplate.Rule.not 22, PEqualNP.UniformTemplate.Rule.and 1 52, PEqualNP.UniformTemplate.Rule.not 51, PEqualNP.UniformTemplate.Rule.and 53 54, PEqualNP.UniformTemplate.Rule.and 5 55, PEqualNP.UniformTemplate.Rule.ex 1 56, PEqualNP.UniformTemplate.Rule.or 47 48, PEqualNP.UniformTemplate.Rule.and 55 19, PEqualNP.UniformTemplate.Rule.and 17 57, PEqualNP.UniformTemplate.Rule.or 59 60, PEqualNP.UniformTemplate.Rule.or 58 61, PEqualNP.UniformTemplate.Rule.and 22 24, PEqualNP.UniformTemplate.Rule.and 26 34, PEqualNP.UniformTemplate.Rule.and 64 35, PEqualNP.UniformTemplate.Rule.ex 3 65, PEqualNP.UniformTemplate.Rule.and 63 66, PEqualNP.UniformTemplate.Rule.and 46 3, PEqualNP.UniformTemplate.Rule.not 67, PEqualNP.UniformTemplate.Rule.and 68 69, PEqualNP.UniformTemplate.Rule.ex 3 39, PEqualNP.UniformTemplate.Rule.ex 2 71, PEqualNP.UniformTemplate.Rule.not 72, PEqualNP.UniformTemplate.Rule.and 1 73, PEqualNP.UniformTemplate.Rule.and 5 74, PEqualNP.UniformTemplate.Rule.ex 1 75, PEqualNP.UniformTemplate.Rule.and 74 19, PEqualNP.UniformTemplate.Rule.and 17 76, PEqualNP.UniformTemplate.Rule.or 77 78, PEqualNP.UniformTemplate.Rule.or 70 79, PEqualNP.UniformTemplate.Rule.not 44]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    PEqualNP.UniformTemplate.threeCol n m = true →
    PEqualNP.UniformTemplate.answer n 3 m T = true)) := by
  intro T
  exact ⟨formed, fun n m hn h3 => main n m hn h3⟩
