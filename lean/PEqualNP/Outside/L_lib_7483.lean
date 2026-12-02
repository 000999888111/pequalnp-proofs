import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7483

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

-- The three coordinates are the base-n digits in increasing order of place.
def pack {n : ℕ} (x y z : Fin n) : ℕ := x.val + n * (y.val + n * z.val)

private theorem join_lt {n k u v : ℕ} (hu : u < n) (hv : v < k) :
    u + n * v < n * k := by
  calc
    u + n * v < n + n * v := by omega
    _ = n * (v + 1) := by ring
    _ ≤ n * k := Nat.mul_le_mul_left _ hv

theorem pack_lt {n : ℕ} (x y z : Fin n) : pack x y z < n ^ 3 := by
  simpa [pack, pow_succ, Nat.mul_comm, Nat.mul_assoc] using
    join_lt x.isLt (join_lt y.isLt z.isLt)

theorem pack_surj {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    ∃ x y z : Fin n, pack x y z = t := by
  have hz : t / n / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn, Nat.div_lt_iff_lt_mul hn]
    simpa [pow_succ] using ht
  exact ⟨⟨_, Nat.mod_lt t hn⟩, ⟨_, Nat.mod_lt (t / n) hn⟩, ⟨_, hz⟩, by
    simp only [pack, Nat.mod_add_div]⟩

@[local simp] theorem digit1 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 1 = x := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

@[local simp] theorem digit2 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 2 = y := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

@[local simp] theorem digit3 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 3 = z := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, pow_two, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt, Nat.mod_eq_of_lt z.isLt]

@[local simp] theorem replace1 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 1 v = pack v y z := by
  simp only [setDig, digit1, Nat.reduceSub, pow_zero, Nat.mul_one]
  simp [pack, Nat.add_comm]

@[local simp] theorem replace2 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 2 v = pack x v z := by
  simp only [setDig, digit2, Nat.reduceSub, pow_one]
  unfold pack
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n]
  omega

@[local simp] theorem replace3 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 3 v = pack x y v := by
  simp only [setDig, digit3, Nat.reduceSub]
  unfold pack
  have expand (a : ℕ) : (x : ℕ) + n * ((y : ℕ) + n * a) = x + n * y + a * n ^ 2 := by ring
  rw [expand, expand]
  omega

-- A well-scoped rule can read its inputs from the completed round.
def run (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :=
  rs.foldl (fun l r => l ++ [evalRule n 3 m s l r]) acc

theorem run_extends (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    ∃ tail, run n m s rs acc = acc ++ tail := by
  induction rs generalizing acc with
  | nil => exact ⟨[], by simp [run]⟩
  | cons r rs ih =>
    obtain ⟨tail, h⟩ := ih (acc ++ [evalRule n 3 m s acc r])
    exact ⟨evalRule n 3 m s acc r :: tail, h.trans (by simp)⟩

theorem run_length (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    (run n m s rs acc).length = acc.length + rs.length := by
  induction rs generalizing acc with
  | nil => simp [run]
  | cons r rs ih =>
    change (run _ _ _ rs (_ ++ [_])).length = _
    rw [ih]
    simp
    omega

def needed : Rule → ℕ
  | .and i j | .or i j => max (i - 1 + 1) (j - 1 + 1)
  | .not i | .ex _ i => i - 1 + 1
  | _ => 0

theorem eval_extend (n m : ℕ) (s l tail : List ℕ) (r : Rule) (h : needed r ≤ l.length) :
    evalRule n 3 m s l r = evalRule n 3 m s (l ++ tail) r := by
  have read (i : ℕ) (hi : i - 1 < l.length) : getRel (l ++ tail) i = getRel l i :=
    List.getD_append _ _ _ _ hi
  cases r <;> simp_all [needed, evalRule]

def template : List Rule :=
  [.prev 23, .prev 46, .prev 52, .eq 1 2, .eq 1 3, .eq 2 3,
   .lt 2 1, .E 1 2, .or 2 4, .or 3 8, .and 4 1, .ex 1 11,
   .and 12 7, .ex 2 13, .ex 1 14, .not 15, .or 14 16, .and 4 17,
   .ex 1 18, .and 19 7, .ex 2 20, .not 21, .and 17 22, .and 23 10,
   .ex 1 24, .and 4 25, .ex 2 26, .and 6 25, .ex 2 28, .and 6 9,
   .ex 2 30, .and 5 9, .ex 1 32, .and 6 10, .ex 2 34, .and 5 10,
   .ex 1 36, .and 31 33, .ex 3 38, .and 35 37, .and 29 40, .ex 3 41,
   .and 27 25, .and 43 42, .or 39 44, .or 9 45, .and 31 37, .ex 3 47,
   .and 35 33, .ex 3 49, .or 48 50, .or 10 51, .and 4 52, .not 53]

theorem row_eq (n m : ℕ) (s : List ℕ) (i : ℕ) (r : Rule)
    (split : template = template.take (i - 1) ++ r :: template.drop i)
    (len : (template.take (i - 1)).length = i - 1) (hr : needed r ≤ i - 1) :
    let out := UniformTemplate.round n 3 m template s
    getRel out i = evalRule n 3 m s out r := by
  let l := run n m s (template.take (i - 1)) []
  let v := evalRule n 3 m s l r
  have hl : l.length = i - 1 := by simp [l, run_length, len]
  have expand : UniformTemplate.round n 3 m template s = run n m s (template.drop i) (l ++ [v]) := by
    unfold UniformTemplate.round
    conv_lhs => rw [split, List.foldl_append]
    rfl
  obtain ⟨tail, ht⟩ := run_extends n m s (template.drop i) (l ++ [v])
  dsimp only
  rw [expand, ht, List.append_assoc]
  have he := eval_extend n m s l ([v] ++ tail) r (hl ▸ hr)
  rw [← he]
  unfold getRel
  rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
  rfl

def Holds {n : ℕ} (s : List ℕ) (i : ℕ) (x y z : Fin n) : Prop :=
  (getRel s i).testBit (pack x y z) = true

theorem any_vertex {n : ℕ} (f : ℕ → Bool) :
    (List.range n).any f = true ↔ ∃ v : Fin n, f v = true := by
  simp only [List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨v, h, hv⟩ => ⟨⟨v, h⟩, hv⟩, fun ⟨v, hv⟩ => ⟨_, v.isLt, hv⟩⟩

-- Interpret each rule on a triple of vertices.
section
variable {n m : ℕ} {s o : List ℕ} {i j k : ℕ} {x y z : Fin n}

theorem bit_prev (h : getRel o i = evalRule n 3 m s o (.prev j)) :
    Holds o i x y z ↔ Holds s j x y z := by
  unfold Holds
  rw [h]
  rfl

theorem bit_and (h : getRel o i = evalRule n 3 m s o (.and j k)) :
    Holds o i x y z ↔ Holds o j x y z ∧ Holds o k x y z := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem bit_or (h : getRel o i = evalRule n 3 m s o (.or j k)) :
    Holds o i x y z ↔ Holds o j x y z ∨ Holds o k x y z := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem bit_not (h : getRel o i = evalRule n 3 m s o (.not j)) :
    Holds o i x y z ↔ ¬ Holds o j x y z := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pack_lt]

theorem bit_edge (h : getRel o i = evalRule n 3 m s o (.E 1 2)) :
    Holds o i x y z ↔ adj m x y = true := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_less (h : getRel o i = evalRule n 3 m s o (.lt 2 1)) :
    Holds o i x y z ↔ y < x := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq12 (h : getRel o i = evalRule n 3 m s o (.eq 1 2)) :
    Holds o i x y z ↔ x = y := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_eq13 (h : getRel o i = evalRule n 3 m s o (.eq 1 3)) :
    Holds o i x y z ↔ x = z := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_eq23 (h : getRel o i = evalRule n 3 m s o (.eq 2 3)) :
    Holds o i x y z ↔ y = z := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_ex1 (h : getRel o i = evalRule n 3 m s o (.ex 1 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j v y z := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace1]

theorem bit_ex2 (h : getRel o i = evalRule n 3 m s o (.ex 2 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x v z := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace2]

theorem bit_ex3 (h : getRel o i = evalRule n 3 m s o (.ex 3 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x y v := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace3]

end

abbrev Mark {n : ℕ} (m : ℕ) (s : List ℕ) (i : ℕ) (x y z : Fin n) :=
  Holds (UniformTemplate.round n 3 m template s) i x y z

section
variable {n m : ℕ} {s : List ℕ} {x y z : Fin n}

theorem row1 : Mark m s 1 x y z ↔ Holds s 23 x y z :=
  bit_prev (row_eq n m s 1 (.prev 23) rfl rfl (by decide))

theorem row2 : Mark m s 2 x y z ↔ Holds s 46 x y z :=
  bit_prev (row_eq n m s 2 (.prev 46) rfl rfl (by decide))

theorem row3 : Mark m s 3 x y z ↔ Holds s 52 x y z :=
  bit_prev (row_eq n m s 3 (.prev 52) rfl rfl (by decide))

theorem row4 : Mark m s 4 x y z ↔ x = y :=
  bit_eq12 (row_eq n m s 4 (.eq 1 2) rfl rfl (by decide))

theorem row5 : Mark m s 5 x y z ↔ x = z :=
  bit_eq13 (row_eq n m s 5 (.eq 1 3) rfl rfl (by decide))

theorem row6 : Mark m s 6 x y z ↔ y = z :=
  bit_eq23 (row_eq n m s 6 (.eq 2 3) rfl rfl (by decide))

theorem row7 : Mark m s 7 x y z ↔ y < x :=
  bit_less (row_eq n m s 7 (.lt 2 1) rfl rfl (by decide))

theorem row8 : Mark m s 8 x y z ↔ adj m x y = true :=
  bit_edge (row_eq n m s 8 (.E 1 2) rfl rfl (by decide))

theorem row9 : Mark m s 9 x y z ↔ Mark m s 2 x y z ∨ Mark m s 4 x y z :=
  bit_or (row_eq n m s 9 (.or 2 4) rfl rfl (by decide))

theorem row10 : Mark m s 10 x y z ↔ Mark m s 3 x y z ∨ Mark m s 8 x y z :=
  bit_or (row_eq n m s 10 (.or 3 8) rfl rfl (by decide))

theorem row11 : Mark m s 11 x y z ↔ Mark m s 4 x y z ∧ Mark m s 1 x y z :=
  bit_and (row_eq n m s 11 (.and 4 1) rfl rfl (by decide))

theorem row12 : Mark m s 12 x y z ↔ ∃ v : Fin n, Mark m s 11 v y z :=
  bit_ex1 (row_eq n m s 12 (.ex 1 11) rfl rfl (by decide))

theorem row13 : Mark m s 13 x y z ↔ Mark m s 12 x y z ∧ Mark m s 7 x y z :=
  bit_and (row_eq n m s 13 (.and 12 7) rfl rfl (by decide))

theorem row14 : Mark m s 14 x y z ↔ ∃ v : Fin n, Mark m s 13 x v z :=
  bit_ex2 (row_eq n m s 14 (.ex 2 13) rfl rfl (by decide))

theorem row15 : Mark m s 15 x y z ↔ ∃ v : Fin n, Mark m s 14 v y z :=
  bit_ex1 (row_eq n m s 15 (.ex 1 14) rfl rfl (by decide))

theorem row16 : Mark m s 16 x y z ↔ ¬ Mark m s 15 x y z :=
  bit_not (row_eq n m s 16 (.not 15) rfl rfl (by decide))

theorem row17 : Mark m s 17 x y z ↔ Mark m s 14 x y z ∨ Mark m s 16 x y z :=
  bit_or (row_eq n m s 17 (.or 14 16) rfl rfl (by decide))

theorem row18 : Mark m s 18 x y z ↔ Mark m s 4 x y z ∧ Mark m s 17 x y z :=
  bit_and (row_eq n m s 18 (.and 4 17) rfl rfl (by decide))

theorem row19 : Mark m s 19 x y z ↔ ∃ v : Fin n, Mark m s 18 v y z :=
  bit_ex1 (row_eq n m s 19 (.ex 1 18) rfl rfl (by decide))

theorem row20 : Mark m s 20 x y z ↔ Mark m s 19 x y z ∧ Mark m s 7 x y z :=
  bit_and (row_eq n m s 20 (.and 19 7) rfl rfl (by decide))

theorem row21 : Mark m s 21 x y z ↔ ∃ v : Fin n, Mark m s 20 x v z :=
  bit_ex2 (row_eq n m s 21 (.ex 2 20) rfl rfl (by decide))

theorem row22 : Mark m s 22 x y z ↔ ¬ Mark m s 21 x y z :=
  bit_not (row_eq n m s 22 (.not 21) rfl rfl (by decide))

theorem row23 : Mark m s 23 x y z ↔ Mark m s 17 x y z ∧ Mark m s 22 x y z :=
  bit_and (row_eq n m s 23 (.and 17 22) rfl rfl (by decide))

theorem row24 : Mark m s 24 x y z ↔ Mark m s 23 x y z ∧ Mark m s 10 x y z :=
  bit_and (row_eq n m s 24 (.and 23 10) rfl rfl (by decide))

theorem row25 : Mark m s 25 x y z ↔ ∃ v : Fin n, Mark m s 24 v y z :=
  bit_ex1 (row_eq n m s 25 (.ex 1 24) rfl rfl (by decide))

theorem row26 : Mark m s 26 x y z ↔ Mark m s 4 x y z ∧ Mark m s 25 x y z :=
  bit_and (row_eq n m s 26 (.and 4 25) rfl rfl (by decide))

theorem row27 : Mark m s 27 x y z ↔ ∃ v : Fin n, Mark m s 26 x v z :=
  bit_ex2 (row_eq n m s 27 (.ex 2 26) rfl rfl (by decide))

theorem row28 : Mark m s 28 x y z ↔ Mark m s 6 x y z ∧ Mark m s 25 x y z :=
  bit_and (row_eq n m s 28 (.and 6 25) rfl rfl (by decide))

theorem row29 : Mark m s 29 x y z ↔ ∃ v : Fin n, Mark m s 28 x v z :=
  bit_ex2 (row_eq n m s 29 (.ex 2 28) rfl rfl (by decide))

theorem row30 : Mark m s 30 x y z ↔ Mark m s 6 x y z ∧ Mark m s 9 x y z :=
  bit_and (row_eq n m s 30 (.and 6 9) rfl rfl (by decide))

theorem row31 : Mark m s 31 x y z ↔ ∃ v : Fin n, Mark m s 30 x v z :=
  bit_ex2 (row_eq n m s 31 (.ex 2 30) rfl rfl (by decide))

theorem row32 : Mark m s 32 x y z ↔ Mark m s 5 x y z ∧ Mark m s 9 x y z :=
  bit_and (row_eq n m s 32 (.and 5 9) rfl rfl (by decide))

theorem row33 : Mark m s 33 x y z ↔ ∃ v : Fin n, Mark m s 32 v y z :=
  bit_ex1 (row_eq n m s 33 (.ex 1 32) rfl rfl (by decide))

theorem row34 : Mark m s 34 x y z ↔ Mark m s 6 x y z ∧ Mark m s 10 x y z :=
  bit_and (row_eq n m s 34 (.and 6 10) rfl rfl (by decide))

theorem row35 : Mark m s 35 x y z ↔ ∃ v : Fin n, Mark m s 34 x v z :=
  bit_ex2 (row_eq n m s 35 (.ex 2 34) rfl rfl (by decide))

theorem row36 : Mark m s 36 x y z ↔ Mark m s 5 x y z ∧ Mark m s 10 x y z :=
  bit_and (row_eq n m s 36 (.and 5 10) rfl rfl (by decide))

theorem row37 : Mark m s 37 x y z ↔ ∃ v : Fin n, Mark m s 36 v y z :=
  bit_ex1 (row_eq n m s 37 (.ex 1 36) rfl rfl (by decide))

theorem row38 : Mark m s 38 x y z ↔ Mark m s 31 x y z ∧ Mark m s 33 x y z :=
  bit_and (row_eq n m s 38 (.and 31 33) rfl rfl (by decide))

theorem row39 : Mark m s 39 x y z ↔ ∃ v : Fin n, Mark m s 38 x y v :=
  bit_ex3 (row_eq n m s 39 (.ex 3 38) rfl rfl (by decide))

theorem row40 : Mark m s 40 x y z ↔ Mark m s 35 x y z ∧ Mark m s 37 x y z :=
  bit_and (row_eq n m s 40 (.and 35 37) rfl rfl (by decide))

theorem row41 : Mark m s 41 x y z ↔ Mark m s 29 x y z ∧ Mark m s 40 x y z :=
  bit_and (row_eq n m s 41 (.and 29 40) rfl rfl (by decide))

theorem row42 : Mark m s 42 x y z ↔ ∃ v : Fin n, Mark m s 41 x y v :=
  bit_ex3 (row_eq n m s 42 (.ex 3 41) rfl rfl (by decide))

theorem row43 : Mark m s 43 x y z ↔ Mark m s 27 x y z ∧ Mark m s 25 x y z :=
  bit_and (row_eq n m s 43 (.and 27 25) rfl rfl (by decide))

theorem row44 : Mark m s 44 x y z ↔ Mark m s 43 x y z ∧ Mark m s 42 x y z :=
  bit_and (row_eq n m s 44 (.and 43 42) rfl rfl (by decide))

theorem row45 : Mark m s 45 x y z ↔ Mark m s 39 x y z ∨ Mark m s 44 x y z :=
  bit_or (row_eq n m s 45 (.or 39 44) rfl rfl (by decide))

theorem row46 : Mark m s 46 x y z ↔ Mark m s 9 x y z ∨ Mark m s 45 x y z :=
  bit_or (row_eq n m s 46 (.or 9 45) rfl rfl (by decide))

theorem row47 : Mark m s 47 x y z ↔ Mark m s 31 x y z ∧ Mark m s 37 x y z :=
  bit_and (row_eq n m s 47 (.and 31 37) rfl rfl (by decide))

theorem row48 : Mark m s 48 x y z ↔ ∃ v : Fin n, Mark m s 47 x y v :=
  bit_ex3 (row_eq n m s 48 (.ex 3 47) rfl rfl (by decide))

theorem row49 : Mark m s 49 x y z ↔ Mark m s 35 x y z ∧ Mark m s 33 x y z :=
  bit_and (row_eq n m s 49 (.and 35 33) rfl rfl (by decide))

theorem row50 : Mark m s 50 x y z ↔ ∃ v : Fin n, Mark m s 49 x y v :=
  bit_ex3 (row_eq n m s 50 (.ex 3 49) rfl rfl (by decide))

theorem row51 : Mark m s 51 x y z ↔ Mark m s 48 x y z ∨ Mark m s 50 x y z :=
  bit_or (row_eq n m s 51 (.or 48 50) rfl rfl (by decide))

theorem row52 : Mark m s 52 x y z ↔ Mark m s 10 x y z ∨ Mark m s 51 x y z :=
  bit_or (row_eq n m s 52 (.or 10 51) rfl rfl (by decide))

theorem row53 : Mark m s 53 x y z ↔ Mark m s 4 x y z ∧ Mark m s 52 x y z :=
  bit_and (row_eq n m s 53 (.and 4 52) rfl rfl (by decide))

end

def Sound {n : ℕ} (c : Fin n → Fin 3) (s : List ℕ) : Prop :=
  (∃ P : Fin n → Prop, ∀ x y z, Holds s 23 x y z ↔ P x) ∧
  (∀ x y z, Holds s 46 x y z → c x = c y) ∧
  (∀ x y z, Holds s 52 x y z → c x ≠ c y)

section
variable {n m : ℕ} {s : List ℕ}

-- Rule 23 selects the least vertex satisfying rule 17.
theorem seed_step (P : Fin n → Prop) (hP : ∀ x y z, Holds s 23 x y z ↔ P x) :
    ∃ S : Fin n → Prop, (∀ x y z, Mark m s 23 x y z ↔ S x) ∧ ∀ u v, S u → S v → u = v := by
  let lower (x : Fin n) := ∃ v, P v ∧ v < x
  let eligible (x : Fin n) := lower x ∨ ¬ ∃ v, lower v
  have h14 (x y z : Fin n) : Mark m s 14 x y z ↔ lower x := by
    simp [row14, row13, row12, row11, row4, row1, hP, row7, lower]
  have h17 (x y z : Fin n) : Mark m s 17 x y z ↔ eligible x := by
    simp only [row17, row16, row15, h14, eligible]
  refine ⟨fun x => eligible x ∧ ¬ ∃ v, eligible v ∧ v < x, ?_, ?_⟩
  · intro x y z
    simp [row23, row22, row21, row20, row19, row18, row4, h17, row7]
  · rintro u v ⟨hu, hmin⟩ ⟨hv, hmin'⟩
    rcases lt_trichotomy u v with h | h | h
    · exact False.elim (hmin' ⟨u, hu, h⟩)
    · exact h
    · exact False.elim (hmin ⟨v, hv, h⟩)

private theorem third_color : ∀ a b d w : Fin 3,
    a ≠ w → b ≠ w → d ≠ w → a ≠ d → d ≠ b → a = b := by decide

theorem sound_step (c : Fin n → Fin 3) (proper : ∀ x y : Fin n, adj m x y = true → c x ≠ c y)
    (hs : Sound c s) : Sound c (UniformTemplate.round n 3 m template s) := by
  obtain ⟨⟨P, hP⟩, equal, distinct⟩ := hs
  obtain ⟨S, hS, unique⟩ := seed_step (m := m) P hP
  have fixedColor : ∃ w : Fin 3, ∀ u, S u → c u = w := by
    by_cases h : ∃ u, S u
    · obtain ⟨v, hv⟩ := h
      exact ⟨c v, fun u hu => congrArg c (unique u v hu hv)⟩
    · exact ⟨0, fun u hu => False.elim (h ⟨u, hu⟩)⟩
  obtain ⟨w, hw⟩ := fixedColor
  have eq9 {x y z : Fin n} (h : Mark m s 9 x y z) : c x = c y := by
    rw [row9, row2, row4] at h
    exact h.elim (equal x y z) (congrArg c)
  have ne10 {x y z : Fin n} (h : Mark m s 10 x y z) : c x ≠ c y := by
    rw [row10, row3, row8] at h
    exact h.elim (distinct x y z) (proper x y)
  have ne25 {x y z : Fin n} (h : Mark m s 25 x y z) : c y ≠ w := by
    simp only [row25, row24, hS] at h
    obtain ⟨u, hu, hne⟩ := h
    exact hw u hu ▸ (ne10 hne).symm
  have ne27 {x y z : Fin n} (h : Mark m s 27 x y z) : c x ≠ w := by
    simp only [row27, row26, row4] at h
    obtain ⟨_, rfl, hv⟩ := h
    exact ne25 hv
  have ne29 {x y z : Fin n} (h : Mark m s 29 x y z) : c z ≠ w := by
    simp only [row29, row28, row6] at h
    obtain ⟨_, rfl, hv⟩ := h
    exact ne25 hv
  have eq31 {x y z : Fin n} (h : Mark m s 31 x y z) : c x = c z := by
    simp only [row31, row30, row6] at h
    obtain ⟨_, rfl, hv⟩ := h
    exact eq9 hv
  have eq33 {x y z : Fin n} (h : Mark m s 33 x y z) : c z = c y := by
    simp only [row33, row32, row5] at h
    obtain ⟨_, rfl, hv⟩ := h
    exact eq9 hv
  have ne35 {x y z : Fin n} (h : Mark m s 35 x y z) : c x ≠ c z := by
    simp only [row35, row34, row6] at h
    obtain ⟨_, rfl, hv⟩ := h
    exact ne10 hv
  have ne37 {x y z : Fin n} (h : Mark m s 37 x y z) : c z ≠ c y := by
    simp only [row37, row36, row5] at h
    obtain ⟨_, rfl, hv⟩ := h
    exact ne10 hv
  refine ⟨⟨S, hS⟩, ?_, ?_⟩
  · intro x y z h
    simp only [row46, row45, row39, row38, row44, row43, row42, row41, row40] at h
    rcases h with h | ⟨v, hx, hy⟩ | ⟨⟨hx, hy⟩, v, hv, hxv, hvy⟩
    · exact eq9 h
    · exact (eq31 hx).trans (eq33 hy)
    · exact third_color _ _ _ w (ne27 hx) (ne25 hy) (ne29 hv) (ne35 hxv) (ne37 hvy)
  · intro x y z h
    simp only [row52, row51, row48, row47, row50, row49] at h
    rcases h with h | ⟨v, hx, hy⟩ | ⟨v, hx, hy⟩
    · exact ne10 h
    · exact fun he => ne37 hy ((eq31 hx).symm.trans he)
    · exact fun he => ne35 hx (he.trans (eq33 hy).symm)

theorem full_step (hn : 0 < n) (c : Fin n → Fin 3)
    (hs : Sound c (UniformTemplate.round n 3 m template s)) :
    getRel (UniformTemplate.round n 3 m template s) 54 = 2 ^ (n ^ 3) - 1 := by
  let o := UniformTemplate.round n 3 m template s
  have emptyConflict : getRel o 53 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [Nat.zero_testBit]
    by_cases ht : t < n ^ 3
    · obtain ⟨x, y, z, rfl⟩ := pack_surj hn ht
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨hxy, hne⟩ := row53.mp (show Mark m s 53 x y z from h)
      exact hs.2.2 x y z hne (congrArg c (row4.mp hxy))
    · rw [show getRel o 53 = getRel o 4 &&& getRel o 52 from
          row_eq n m s 53 (.and 4 52) rfl rfl (by decide),
          Nat.testBit_and, show getRel o 4 = _ from row_eq n m s 4 (.eq 1 2) rfl rfl (by decide)]
      simp [evalRule, testBit_maskOf, ht]
  change getRel o 54 = _
  rw [show getRel o 54 = (2 ^ (n ^ 3) - 1) ^^^ getRel o 53 from
    row_eq n m s 54 (.not 53) rfl rfl (by decide), emptyConflict, Nat.xor_zero]

end

theorem full_iter {n m : ℕ} (hn : 0 < n) (c : Fin n → Fin 3)
    (proper : ∀ x y : Fin n, adj m x y = true → c x ≠ c y)
    (k : ℕ) (s : List ℕ) (hs : Sound c s) :
    getRel (iter n 3 m template (k + 1) s) 54 = 2 ^ (n ^ 3) - 1 := by
  induction k generalizing s with
  | zero =>
    rw [iter, iter]
    exact full_step (m := m) (s := s) hn c (sound_step c proper hs)
  | succ k ih =>
    rw [iter]
    exact ih (UniformTemplate.round n 3 m template s) (sound_step c proper hs)

theorem complete (n m : ℕ) (hn : 1 ≤ n) (hc : threeCol n m = true) :
    answer n 3 m template = true := by
  simp only [threeCol, List.any_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨code, _, valid⟩ := hc
  let c (x : Fin n) : Fin 3 := ⟨dig 3 code (x + 1), Nat.mod_lt _ (by decide)⟩
  have proper (x y : Fin n) (hxy : adj m x y = true) : c x ≠ c y := by
    intro he
    have hd : dig 3 code (x + 1) = dig 3 code (y + 1) := congrArg Fin.val he
    have h := valid x x.isLt y y.isLt
    simp [hxy, hd] at h
  let initial : List ℕ := template.map fun _ => 0
  have clearRel (i : ℕ) : getRel initial i = 0 := by
    simp only [getRel, initial, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases template[i - 1]? <;> rfl
  have initialSound : Sound c initial := by
    refine ⟨⟨fun _ => False, ?_⟩, ?_, ?_⟩ <;> simp [Holds, clearRel]
  have len : template.length = 54 := rfl
  have pos : 0 < 54 * n ^ 3 := by positivity
  unfold answer
  rw [len, beq_iff_eq]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hk]
  exact full_iter hn c proper k initial initialSound

end PEqualNP.Outside.L_lib_7483

theorem PEqualNP.Outside.L_lib_7483 : let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.prev 46, PEqualNP.UniformTemplate.Rule.prev 52, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 2 4, PEqualNP.UniformTemplate.Rule.or 3 8, PEqualNP.UniformTemplate.Rule.and 4 1, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.and 12 7, PEqualNP.UniformTemplate.Rule.ex 2 13, PEqualNP.UniformTemplate.Rule.ex 1 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 14 16, PEqualNP.UniformTemplate.Rule.and 4 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 19 7, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 22, PEqualNP.UniformTemplate.Rule.and 23 10, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 4 25, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.and 6 25, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.and 6 9, PEqualNP.UniformTemplate.Rule.ex 2 30, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 32, PEqualNP.UniformTemplate.Rule.and 6 10, PEqualNP.UniformTemplate.Rule.ex 2 34, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.and 31 33, PEqualNP.UniformTemplate.Rule.ex 3 38, PEqualNP.UniformTemplate.Rule.and 35 37, PEqualNP.UniformTemplate.Rule.and 29 40, PEqualNP.UniformTemplate.Rule.ex 3 41, PEqualNP.UniformTemplate.Rule.and 27 25, PEqualNP.UniformTemplate.Rule.and 43 42, PEqualNP.UniformTemplate.Rule.or 39 44, PEqualNP.UniformTemplate.Rule.or 9 45, PEqualNP.UniformTemplate.Rule.and 31 37, PEqualNP.UniformTemplate.Rule.ex 3 47, PEqualNP.UniformTemplate.Rule.and 35 33, PEqualNP.UniformTemplate.Rule.ex 3 49, PEqualNP.UniformTemplate.Rule.or 48 50, PEqualNP.UniformTemplate.Rule.or 10 51, PEqualNP.UniformTemplate.Rule.and 4 52, PEqualNP.UniformTemplate.Rule.not 53]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    PEqualNP.UniformTemplate.threeCol n m = true →
    PEqualNP.UniformTemplate.answer n 3 m T = true) := by
  exact ⟨by decide, PEqualNP.Outside.L_lib_7483.complete⟩
