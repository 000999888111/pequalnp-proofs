import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7515_aux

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

def pack {n : ℕ} (x y : Fin n) : ℕ := x.val + n * y.val

theorem pack_lt {n : ℕ} (x y : Fin n) : pack x y < n ^ 2 := by
  calc
    _ < n * (y.val + 1) := by rw [Nat.mul_succ]; have := x.isLt; unfold pack; omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ y.isLt

theorem pack_surj {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 2) :
    ∃ x y : Fin n, pack x y = t := by
  have hy : t / n < n := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [pow_two] using ht)
  exact ⟨⟨_, Nat.mod_lt t hn⟩, ⟨_, hy⟩, Nat.mod_add_div ..⟩

@[local simp] theorem digit1 {n : ℕ} (x y : Fin n) : dig n (pack x y) 1 = x := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

@[local simp] theorem digit2 {n : ℕ} (x y : Fin n) : dig n (pack x y) 2 = y := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

@[local simp] theorem replace1 {n : ℕ} (x y v : Fin n) :
    setDig n (pack x y) 1 v = pack v y := by
  simp only [setDig, digit1, Nat.reduceSub, pow_zero, Nat.mul_one]
  simp [pack, Nat.add_comm]

@[local simp] theorem replace2 {n : ℕ} (x y v : Fin n) :
    setDig n (pack x y) 2 v = pack x v := by
  simp only [setDig, digit2, Nat.reduceSub, pow_one]
  simp [pack, Nat.mul_comm]

-- A well-scoped rule can read its inputs from the completed round.
def run (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :=
  rs.foldl (fun l r => l ++ [evalRule n 2 m s l r]) acc

theorem run_extends (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    ∃ tail, run n m s rs acc = acc ++ tail := by
  induction rs generalizing acc with
  | nil => exact ⟨[], by simp [run]⟩
  | cons r rs ih =>
    obtain ⟨tail, h⟩ := ih (acc ++ [evalRule n 2 m s acc r])
    exact ⟨evalRule n 2 m s acc r :: tail, h.trans (by simp)⟩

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
    evalRule n 2 m s l r = evalRule n 2 m s (l ++ tail) r := by
  have read (i : ℕ) (hi : i - 1 < l.length) : getRel (l ++ tail) i = getRel l i :=
    List.getD_append _ _ _ _ hi
  cases r <;> simp_all [needed, evalRule]

def template : List Rule :=
  [.prev 78, .prev 66, .prev 71, .prev 72, .prev 73, .prev 79, .eq 1 2,
   .lt 1 2, .lt 2 1, .E 1 2, .and 1 2, .not 1, .and 12 10, .or 11 13,
   .not 4, .and 7 15, .ex 2 16, .and 8 17, .ex 1 18, .not 19, .and 15 20,
   .not 5, .and 21 14, .ex 2 23, .and 21 3, .ex 2 25, .and 22 24, .and 22 26,
   .or 27 28, .and 7 29, .ex 1 30, .and 9 31, .ex 2 32, .not 33, .and 29 34,
   .and 35 28, .ex 1 36, .not 37, .and 35 14, .ex 1 39, .and 35 3, .ex 1 41,
   .and 38 40, .and 37 42, .or 43 44, .and 38 42, .and 37 40, .or 46 47, .not 35,
   .and 27 49, .and 28 49, .and 50 48, .and 51 45, .or 52 53, .and 50 45, .and 51 48,
   .or 55 56, .or 14 3, .not 58, .or 54 57, .not 60, .and 59 54, .and 14 61,
   .or 62 63, .and 3 57, .or 64 65, .and 59 57, .and 3 61, .or 67 68, .and 14 54,
   .or 69 70, .or 4 21, .or 5 35, .ex 2 21, .ex 1 29, .not 75, .and 74 76,
   .eq 1 1, .or 6 77]

theorem row_eq (n m : ℕ) (s : List ℕ) (i : ℕ) (r : Rule)
    (split : template = template.take (i - 1) ++ r :: template.drop i)
    (len : (template.take (i - 1)).length = i - 1) (hr : needed r ≤ i - 1) :
    let out := UniformTemplate.round n 2 m template s
    getRel out i = evalRule n 2 m s out r := by
  let l := run n m s (template.take (i - 1)) []
  let v := evalRule n 2 m s l r
  have hl : l.length = i - 1 := by simp [l, run_length, len]
  have expand : UniformTemplate.round n 2 m template s = run n m s (template.drop i) (l ++ [v]) := by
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

def Holds {n : ℕ} (s : List ℕ) (i : ℕ) (x y : Fin n) : Prop :=
  (getRel s i).testBit (pack x y) = true

theorem any_vertex {n : ℕ} (f : ℕ → Bool) :
    (List.range n).any f = true ↔ ∃ v : Fin n, f v = true := by
  simp only [List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨v, h, hv⟩ => ⟨⟨v, h⟩, hv⟩, fun ⟨v, hv⟩ => ⟨_, v.isLt, hv⟩⟩

-- Interpret each rule on a pair of vertices.
section Bits
variable {n m : ℕ} {s o : List ℕ} {i j k : ℕ} {x y : Fin n}

theorem bit_prev (h : getRel o i = evalRule n 2 m s o (.prev j)) :
    Holds o i x y ↔ Holds s j x y := by
  unfold Holds
  rw [h]
  rfl

theorem bit_and (h : getRel o i = evalRule n 2 m s o (.and j k)) :
    Holds o i x y ↔ Holds o j x y ∧ Holds o k x y := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem bit_or (h : getRel o i = evalRule n 2 m s o (.or j k)) :
    Holds o i x y ↔ Holds o j x y ∨ Holds o k x y := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem bit_not (h : getRel o i = evalRule n 2 m s o (.not j)) :
    Holds o i x y ↔ ¬ Holds o j x y := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pack_lt]

theorem bit_edge (h : getRel o i = evalRule n 2 m s o (.E 1 2)) :
    Holds o i x y ↔ adj m x y = true := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_less (h : getRel o i = evalRule n 2 m s o (.lt 2 1)) :
    Holds o i x y ↔ y < x := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq12 (h : getRel o i = evalRule n 2 m s o (.eq 1 2)) :
    Holds o i x y ↔ x = y := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_ex1 (h : getRel o i = evalRule n 2 m s o (.ex 1 j)) :
    Holds o i x y ↔ ∃ v : Fin n, Holds o j v y := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y), Bool.true_and, any_vertex, replace1]

theorem bit_ex2 (h : getRel o i = evalRule n 2 m s o (.ex 2 j)) :
    Holds o i x y ↔ ∃ v : Fin n, Holds o j x v := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y), Bool.true_and, any_vertex, replace2]

theorem bit_lt12 (h : getRel o i = evalRule n 2 m s o (.lt 1 2)) :
    Holds o i x y ↔ x < y := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq11 (h : getRel o i = evalRule n 2 m s o (.eq 1 1)) :
    Holds o i x y ↔ True := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

end Bits

abbrev Mark {n : ℕ} (m : ℕ) (s : List ℕ) (i : ℕ) (x y : Fin n) :=
  Holds (UniformTemplate.round n 2 m template s) i x y

section Rows
variable {n m : ℕ} {s : List ℕ} {x y : Fin n}

theorem row1 : Mark m s 1 x y ↔ Holds s 78 x y :=
  bit_prev (row_eq n m s 1 (.prev 78) rfl rfl (by decide))

theorem row2 : Mark m s 2 x y ↔ Holds s 66 x y :=
  bit_prev (row_eq n m s 2 (.prev 66) rfl rfl (by decide))

theorem row3 : Mark m s 3 x y ↔ Holds s 71 x y :=
  bit_prev (row_eq n m s 3 (.prev 71) rfl rfl (by decide))

theorem row4 : Mark m s 4 x y ↔ Holds s 72 x y :=
  bit_prev (row_eq n m s 4 (.prev 72) rfl rfl (by decide))

theorem row5 : Mark m s 5 x y ↔ Holds s 73 x y :=
  bit_prev (row_eq n m s 5 (.prev 73) rfl rfl (by decide))

theorem row6 : Mark m s 6 x y ↔ Holds s 79 x y :=
  bit_prev (row_eq n m s 6 (.prev 79) rfl rfl (by decide))

theorem row7 : Mark m s 7 x y ↔ x = y :=
  bit_eq12 (row_eq n m s 7 (.eq 1 2) rfl rfl (by decide))

theorem row8 : Mark m s 8 x y ↔ x < y :=
  bit_lt12 (row_eq n m s 8 (.lt 1 2) rfl rfl (by decide))

theorem row9 : Mark m s 9 x y ↔ y < x :=
  bit_less (row_eq n m s 9 (.lt 2 1) rfl rfl (by decide))

theorem row10 : Mark m s 10 x y ↔ adj m x y = true :=
  bit_edge (row_eq n m s 10 (.E 1 2) rfl rfl (by decide))

theorem row11 : Mark m s 11 x y ↔ Mark m s 1 x y ∧ Mark m s 2 x y :=
  bit_and (row_eq n m s 11 (.and 1 2) rfl rfl (by decide))

theorem row12 : Mark m s 12 x y ↔ ¬ Mark m s 1 x y :=
  bit_not (row_eq n m s 12 (.not 1) rfl rfl (by decide))

theorem row13 : Mark m s 13 x y ↔ Mark m s 12 x y ∧ Mark m s 10 x y :=
  bit_and (row_eq n m s 13 (.and 12 10) rfl rfl (by decide))

theorem row14 : Mark m s 14 x y ↔ Mark m s 11 x y ∨ Mark m s 13 x y :=
  bit_or (row_eq n m s 14 (.or 11 13) rfl rfl (by decide))

theorem row15 : Mark m s 15 x y ↔ ¬ Mark m s 4 x y :=
  bit_not (row_eq n m s 15 (.not 4) rfl rfl (by decide))

theorem row16 : Mark m s 16 x y ↔ Mark m s 7 x y ∧ Mark m s 15 x y :=
  bit_and (row_eq n m s 16 (.and 7 15) rfl rfl (by decide))

theorem row17 : Mark m s 17 x y ↔ ∃ v : Fin n, Mark m s 16 x v :=
  bit_ex2 (row_eq n m s 17 (.ex 2 16) rfl rfl (by decide))

theorem row18 : Mark m s 18 x y ↔ Mark m s 8 x y ∧ Mark m s 17 x y :=
  bit_and (row_eq n m s 18 (.and 8 17) rfl rfl (by decide))

theorem row19 : Mark m s 19 x y ↔ ∃ v : Fin n, Mark m s 18 v y :=
  bit_ex1 (row_eq n m s 19 (.ex 1 18) rfl rfl (by decide))

theorem row20 : Mark m s 20 x y ↔ ¬ Mark m s 19 x y :=
  bit_not (row_eq n m s 20 (.not 19) rfl rfl (by decide))

theorem row21 : Mark m s 21 x y ↔ Mark m s 15 x y ∧ Mark m s 20 x y :=
  bit_and (row_eq n m s 21 (.and 15 20) rfl rfl (by decide))

theorem row22 : Mark m s 22 x y ↔ ¬ Mark m s 5 x y :=
  bit_not (row_eq n m s 22 (.not 5) rfl rfl (by decide))

theorem row23 : Mark m s 23 x y ↔ Mark m s 21 x y ∧ Mark m s 14 x y :=
  bit_and (row_eq n m s 23 (.and 21 14) rfl rfl (by decide))

theorem row24 : Mark m s 24 x y ↔ ∃ v : Fin n, Mark m s 23 x v :=
  bit_ex2 (row_eq n m s 24 (.ex 2 23) rfl rfl (by decide))

theorem row25 : Mark m s 25 x y ↔ Mark m s 21 x y ∧ Mark m s 3 x y :=
  bit_and (row_eq n m s 25 (.and 21 3) rfl rfl (by decide))

theorem row26 : Mark m s 26 x y ↔ ∃ v : Fin n, Mark m s 25 x v :=
  bit_ex2 (row_eq n m s 26 (.ex 2 25) rfl rfl (by decide))

theorem row27 : Mark m s 27 x y ↔ Mark m s 22 x y ∧ Mark m s 24 x y :=
  bit_and (row_eq n m s 27 (.and 22 24) rfl rfl (by decide))

theorem row28 : Mark m s 28 x y ↔ Mark m s 22 x y ∧ Mark m s 26 x y :=
  bit_and (row_eq n m s 28 (.and 22 26) rfl rfl (by decide))

theorem row29 : Mark m s 29 x y ↔ Mark m s 27 x y ∨ Mark m s 28 x y :=
  bit_or (row_eq n m s 29 (.or 27 28) rfl rfl (by decide))

theorem row30 : Mark m s 30 x y ↔ Mark m s 7 x y ∧ Mark m s 29 x y :=
  bit_and (row_eq n m s 30 (.and 7 29) rfl rfl (by decide))

theorem row31 : Mark m s 31 x y ↔ ∃ v : Fin n, Mark m s 30 v y :=
  bit_ex1 (row_eq n m s 31 (.ex 1 30) rfl rfl (by decide))

theorem row32 : Mark m s 32 x y ↔ Mark m s 9 x y ∧ Mark m s 31 x y :=
  bit_and (row_eq n m s 32 (.and 9 31) rfl rfl (by decide))

theorem row33 : Mark m s 33 x y ↔ ∃ v : Fin n, Mark m s 32 x v :=
  bit_ex2 (row_eq n m s 33 (.ex 2 32) rfl rfl (by decide))

theorem row34 : Mark m s 34 x y ↔ ¬ Mark m s 33 x y :=
  bit_not (row_eq n m s 34 (.not 33) rfl rfl (by decide))

theorem row35 : Mark m s 35 x y ↔ Mark m s 29 x y ∧ Mark m s 34 x y :=
  bit_and (row_eq n m s 35 (.and 29 34) rfl rfl (by decide))

theorem row36 : Mark m s 36 x y ↔ Mark m s 35 x y ∧ Mark m s 28 x y :=
  bit_and (row_eq n m s 36 (.and 35 28) rfl rfl (by decide))

theorem row37 : Mark m s 37 x y ↔ ∃ v : Fin n, Mark m s 36 v y :=
  bit_ex1 (row_eq n m s 37 (.ex 1 36) rfl rfl (by decide))

theorem row38 : Mark m s 38 x y ↔ ¬ Mark m s 37 x y :=
  bit_not (row_eq n m s 38 (.not 37) rfl rfl (by decide))

theorem row39 : Mark m s 39 x y ↔ Mark m s 35 x y ∧ Mark m s 14 x y :=
  bit_and (row_eq n m s 39 (.and 35 14) rfl rfl (by decide))

theorem row40 : Mark m s 40 x y ↔ ∃ v : Fin n, Mark m s 39 v y :=
  bit_ex1 (row_eq n m s 40 (.ex 1 39) rfl rfl (by decide))

theorem row41 : Mark m s 41 x y ↔ Mark m s 35 x y ∧ Mark m s 3 x y :=
  bit_and (row_eq n m s 41 (.and 35 3) rfl rfl (by decide))

theorem row42 : Mark m s 42 x y ↔ ∃ v : Fin n, Mark m s 41 v y :=
  bit_ex1 (row_eq n m s 42 (.ex 1 41) rfl rfl (by decide))

theorem row43 : Mark m s 43 x y ↔ Mark m s 38 x y ∧ Mark m s 40 x y :=
  bit_and (row_eq n m s 43 (.and 38 40) rfl rfl (by decide))

theorem row44 : Mark m s 44 x y ↔ Mark m s 37 x y ∧ Mark m s 42 x y :=
  bit_and (row_eq n m s 44 (.and 37 42) rfl rfl (by decide))

theorem row45 : Mark m s 45 x y ↔ Mark m s 43 x y ∨ Mark m s 44 x y :=
  bit_or (row_eq n m s 45 (.or 43 44) rfl rfl (by decide))

theorem row46 : Mark m s 46 x y ↔ Mark m s 38 x y ∧ Mark m s 42 x y :=
  bit_and (row_eq n m s 46 (.and 38 42) rfl rfl (by decide))

theorem row47 : Mark m s 47 x y ↔ Mark m s 37 x y ∧ Mark m s 40 x y :=
  bit_and (row_eq n m s 47 (.and 37 40) rfl rfl (by decide))

theorem row48 : Mark m s 48 x y ↔ Mark m s 46 x y ∨ Mark m s 47 x y :=
  bit_or (row_eq n m s 48 (.or 46 47) rfl rfl (by decide))

theorem row49 : Mark m s 49 x y ↔ ¬ Mark m s 35 x y :=
  bit_not (row_eq n m s 49 (.not 35) rfl rfl (by decide))

theorem row50 : Mark m s 50 x y ↔ Mark m s 27 x y ∧ Mark m s 49 x y :=
  bit_and (row_eq n m s 50 (.and 27 49) rfl rfl (by decide))

theorem row51 : Mark m s 51 x y ↔ Mark m s 28 x y ∧ Mark m s 49 x y :=
  bit_and (row_eq n m s 51 (.and 28 49) rfl rfl (by decide))

theorem row52 : Mark m s 52 x y ↔ Mark m s 50 x y ∧ Mark m s 48 x y :=
  bit_and (row_eq n m s 52 (.and 50 48) rfl rfl (by decide))

theorem row53 : Mark m s 53 x y ↔ Mark m s 51 x y ∧ Mark m s 45 x y :=
  bit_and (row_eq n m s 53 (.and 51 45) rfl rfl (by decide))

theorem row54 : Mark m s 54 x y ↔ Mark m s 52 x y ∨ Mark m s 53 x y :=
  bit_or (row_eq n m s 54 (.or 52 53) rfl rfl (by decide))

theorem row55 : Mark m s 55 x y ↔ Mark m s 50 x y ∧ Mark m s 45 x y :=
  bit_and (row_eq n m s 55 (.and 50 45) rfl rfl (by decide))

theorem row56 : Mark m s 56 x y ↔ Mark m s 51 x y ∧ Mark m s 48 x y :=
  bit_and (row_eq n m s 56 (.and 51 48) rfl rfl (by decide))

theorem row57 : Mark m s 57 x y ↔ Mark m s 55 x y ∨ Mark m s 56 x y :=
  bit_or (row_eq n m s 57 (.or 55 56) rfl rfl (by decide))

theorem row58 : Mark m s 58 x y ↔ Mark m s 14 x y ∨ Mark m s 3 x y :=
  bit_or (row_eq n m s 58 (.or 14 3) rfl rfl (by decide))

theorem row59 : Mark m s 59 x y ↔ ¬ Mark m s 58 x y :=
  bit_not (row_eq n m s 59 (.not 58) rfl rfl (by decide))

theorem row60 : Mark m s 60 x y ↔ Mark m s 54 x y ∨ Mark m s 57 x y :=
  bit_or (row_eq n m s 60 (.or 54 57) rfl rfl (by decide))

theorem row61 : Mark m s 61 x y ↔ ¬ Mark m s 60 x y :=
  bit_not (row_eq n m s 61 (.not 60) rfl rfl (by decide))

theorem row62 : Mark m s 62 x y ↔ Mark m s 59 x y ∧ Mark m s 54 x y :=
  bit_and (row_eq n m s 62 (.and 59 54) rfl rfl (by decide))

theorem row63 : Mark m s 63 x y ↔ Mark m s 14 x y ∧ Mark m s 61 x y :=
  bit_and (row_eq n m s 63 (.and 14 61) rfl rfl (by decide))

theorem row64 : Mark m s 64 x y ↔ Mark m s 62 x y ∨ Mark m s 63 x y :=
  bit_or (row_eq n m s 64 (.or 62 63) rfl rfl (by decide))

theorem row65 : Mark m s 65 x y ↔ Mark m s 3 x y ∧ Mark m s 57 x y :=
  bit_and (row_eq n m s 65 (.and 3 57) rfl rfl (by decide))

theorem row66 : Mark m s 66 x y ↔ Mark m s 64 x y ∨ Mark m s 65 x y :=
  bit_or (row_eq n m s 66 (.or 64 65) rfl rfl (by decide))

theorem row67 : Mark m s 67 x y ↔ Mark m s 59 x y ∧ Mark m s 57 x y :=
  bit_and (row_eq n m s 67 (.and 59 57) rfl rfl (by decide))

theorem row68 : Mark m s 68 x y ↔ Mark m s 3 x y ∧ Mark m s 61 x y :=
  bit_and (row_eq n m s 68 (.and 3 61) rfl rfl (by decide))

theorem row69 : Mark m s 69 x y ↔ Mark m s 67 x y ∨ Mark m s 68 x y :=
  bit_or (row_eq n m s 69 (.or 67 68) rfl rfl (by decide))

theorem row70 : Mark m s 70 x y ↔ Mark m s 14 x y ∧ Mark m s 54 x y :=
  bit_and (row_eq n m s 70 (.and 14 54) rfl rfl (by decide))

theorem row71 : Mark m s 71 x y ↔ Mark m s 69 x y ∨ Mark m s 70 x y :=
  bit_or (row_eq n m s 71 (.or 69 70) rfl rfl (by decide))

theorem row72 : Mark m s 72 x y ↔ Mark m s 4 x y ∨ Mark m s 21 x y :=
  bit_or (row_eq n m s 72 (.or 4 21) rfl rfl (by decide))

theorem row73 : Mark m s 73 x y ↔ Mark m s 5 x y ∨ Mark m s 35 x y :=
  bit_or (row_eq n m s 73 (.or 5 35) rfl rfl (by decide))

theorem row74 : Mark m s 74 x y ↔ ∃ v : Fin n, Mark m s 21 x v :=
  bit_ex2 (row_eq n m s 74 (.ex 2 21) rfl rfl (by decide))

theorem row75 : Mark m s 75 x y ↔ ∃ v : Fin n, Mark m s 29 v y :=
  bit_ex1 (row_eq n m s 75 (.ex 1 29) rfl rfl (by decide))

theorem row76 : Mark m s 76 x y ↔ ¬ Mark m s 75 x y :=
  bit_not (row_eq n m s 76 (.not 75) rfl rfl (by decide))

theorem row77 : Mark m s 77 x y ↔ Mark m s 74 x y ∧ Mark m s 76 x y :=
  bit_and (row_eq n m s 77 (.and 74 76) rfl rfl (by decide))

theorem row78 : Mark m s 78 x y ↔ True :=
  bit_eq11 (row_eq n m s 78 (.eq 1 1) rfl rfl (by decide))

theorem row79 : Mark m s 79 x y ↔ Mark m s 6 x y ∨ Mark m s 77 x y :=
  bit_or (row_eq n m s 79 (.or 6 77) rfl rfl (by decide))

end Rows

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 3)

-- The first round reads the graph through rule 14. Later rounds read the stored entries.
def Reads {n : ℕ} (m : ℕ) (s : List ℕ) (A : Mat n) (k : ℕ) (U : Fin n → Prop)
    (failed : Prop) : Prop :=
  (∀ x y, Mark m s 14 x y ↔ A x y = 1) ∧
  (∀ x y, Mark m s 3 x y ↔ A x y = 2) ∧
  (∀ x y : Fin n, Mark m s 4 x y ↔ y.val < k) ∧
  (∀ x y, Mark m s 5 x y ↔ U x) ∧
  (∀ x y : Fin n, Mark m s 6 x y ↔ failed)

def Candidate {n : ℕ} (A : Mat n) (k : ℕ) (U : Fin n → Prop) (i : Fin n) :=
  ¬ U i ∧ ∃ c : Fin n, c.val = k ∧ A i c ≠ 0

def First {n : ℕ} (q : Fin n → Prop) (i : Fin n) := q i ∧ ¬ ∃ z, z < i ∧ q z

lemma first_exists {n : ℕ} {q : Fin n → Prop} (h : ∃ i, q i) :
    ∃ p, ∀ i, First q i ↔ i = p := by
  classical
  let S := Finset.univ.filter q
  have hs : S.Nonempty := by simpa [S, Finset.Nonempty] using h
  let p := S.min' hs
  have hp : q p := (Finset.mem_filter.mp (Finset.min'_mem S hs)).2
  have low (i) (hi : q i) : p ≤ i :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  refine ⟨p, fun i => ⟨fun ⟨hi, hmin⟩ => le_antisymm ?_ (low i hi), ?_⟩⟩
  · exact le_of_not_gt fun hlt => hmin ⟨p, hlt, hp⟩
  · rintro rfl
    exact ⟨hp, fun ⟨z, hz, hq⟩ => (low z hq).not_gt hz⟩

lemma nonzero_values : ∀ a : ZMod 3, a ≠ 0 ↔ a = 1 ∨ a = 2 := by decide

section Gates
variable {n m k : ℕ} {s : List ℕ} {A : Mat n} {U : Fin n → Prop} {f : Prop}
variable (h : Reads m s A k U f)
include h

theorem selected_column (x y : Fin n) : Mark m s 21 x y ↔ y.val = k := by
  rcases h with ⟨_, _, doneCol, _, _⟩
  simp only [row21, row15, row20, row19, row18, row8, row17, row16, row7, doneCol]
  simp only [not_lt]
  constructor
  · rintro ⟨hy, hmin⟩
    by_contra hne
    exact hmin ⟨⟨k, by omega⟩, show k < y.val by omega, ⟨k, by omega⟩, rfl, le_rfl⟩
  · rintro he
    refine ⟨he.ge, ?_⟩
    rintro ⟨v, hlt, _, rfl, hv⟩
    exact (not_lt_of_ge hv) (he ▸ (show v.val < y.val from hlt))

theorem eligible_one (x y : Fin n) : Mark m s 27 x y ↔
    ¬ U x ∧ ∃ c : Fin n, c.val = k ∧ A x c = 1 := by
  simp only [row27, row22, h.2.2.2.1, row24, row23, selected_column h, h.1]

theorem eligible_two (x y : Fin n) : Mark m s 28 x y ↔
    ¬ U x ∧ ∃ c : Fin n, c.val = k ∧ A x c = 2 := by
  simp only [row28, row22, h.2.2.2.1, row26, row25, selected_column h, h.2.1]

theorem candidate_bit (x y : Fin n) : Mark m s 29 x y ↔ Candidate A k U x := by
  simp only [row29, eligible_one h, eligible_two h, Candidate, nonzero_values]
  simp only [and_or_left, exists_or]

theorem pivot_bit (x y : Fin n) : Mark m s 35 x y ↔ First (Candidate A k U) x := by
  simp only [row35, row34, row33, row32, row9, row31, row30, row7, candidate_bit h, First]
  simp

theorem failure_bit (x y : Fin n) : Mark m s 79 x y ↔
    f ∨ (∃ c : Fin n, c.val = k) ∧ ¬ ∃ i, Candidate A k U i := by
  simp only [row79, h.2.2.2.2, row77, row74, row76, row75, selected_column h, candidate_bit h]

theorem done_bit (x y : Fin n) : Mark m s 72 x y ↔ y.val < k + 1 := by
  rw [row72, h.2.2.1, selected_column h]
  omega

end Gates

-- Truth tables for the multiplier, the additive correction and the resulting entry.
abbrev Signed (neg : Prop) (a b : Prop) := (¬ neg ∧ a) ∨ (neg ∧ b)
abbrev Mix (a b u v : Prop) := (a ∧ u) ∨ (b ∧ v)
abbrev SumBit (a b u v : Prop) := ((¬ (a ∨ b) ∧ u) ∨ (a ∧ ¬ (u ∨ v))) ∨ (b ∧ v)

lemma sum_one : ∀ a d : ZMod 3, SumBit (a=1) (a=2) (d=1) (d=2) ↔ a+d=1 := by decide
lemma sum_two : ∀ a d : ZMod 3, SumBit (a=2) (a=1) (d=2) (d=1) ↔ a+d=2 := by decide

lemma mix_product : ∀ (a b d : ZMod 3), b ≠ 0 →
    let u := Signed (b=2) (d=1) (d=2)
    let v := Signed (b=2) (d=2) (d=1)
    (Mix (a=1) (a=2) v u ↔ -(a*b)*d=1) ∧
    (Mix (a=1) (a=2) u v ↔ -(a*b)*d=2) := by decide

lemma mix_bits : ∀ (a b d : ZMod 3), b ≠ 0 →
    let u := Signed (b=2) (d=1) (d=2)
    let v := Signed (b=2) (d=2) (d=1)
    (Mix (a=1) (a=2) v u ↔ -(a/b)*d=1) ∧
    (Mix (a=1) (a=2) u v ↔ -(a/b)*d=2)  := by
  intro a b d nz
  have sq : ∀ t : ZMod 3, t ≠ 0 → t*t=1 := by decide
  rw [div_eq_mul_inv, ZMod.inv_eq_of_mul_eq_one 3 b b (sq b nz)]
  exact mix_product a b d nz

section Update
variable {n m : ℕ} {s : List ℕ} {x y : Fin n}

theorem added_bits (a d : ZMod 3)
    (o : Mark m s 14 x y ↔ a=1) (t : Mark m s 3 x y ↔ a=2)
    (u : Mark m s 54 x y ↔ d=1) (v : Mark m s 57 x y ↔ d=2) :
    (Mark m s 66 x y ↔ a+d=1) ∧ (Mark m s 71 x y ↔ a+d=2) := by
  simp only [row66, row64, row62, row59, row58, row63, row61, row60, row65,
    row71, row69, row67, row68, row70, o, t, u, v]
  refine ⟨sum_one a d, ?_⟩
  simpa only [SumBit, or_comm] using sum_two a d

end Update

section Transitions
variable {n m k : ℕ} {s : List ℕ} {A : Mat n} {U : Fin n → Prop} {f : Prop}
variable (h : Reads m s A k U f)
include h

theorem idle_entries (none : ¬ ∃ i, Candidate A k U i) (x y : Fin n) :
    (Mark m s 66 x y ↔ A x y=1) ∧ (Mark m s 71 x y ↔ A x y=2) := by
  have idle (i j : Fin n) : ¬ Mark m s 35 i j := fun hp => none ⟨i, ((pivot_bit h i j).mp hp).1⟩
  have hu : ¬ Mark m s 54 x y := by
    simp [row54, row52, row53, row48, row46, row47, row45, row43, row44, row40, row39,
      row42, row41, idle]
  have hv : ¬ Mark m s 57 x y := by
    simp [row57, row55, row56, row48, row46, row47, row45, row43, row44, row40, row39,
      row42, row41, idle]
  simpa using added_bits (A x y) 0 (h.1 x y) (h.2.1 x y) (by simpa using hu) (by simpa [show (0 : ZMod 3) ≠ 2 by decide] using hv)

noncomputable def delta {n : ℕ} (A : Mat n) (U : Fin n → Prop) (c p i : Fin n) : ZMod 3 :=
  open Classical in if ¬ U i ∧ i ≠ p then -(A i c / A p c) else 0

noncomputable def reduced {n : ℕ} (A : Mat n) (U : Fin n → Prop) (c p : Fin n) : Mat n :=
  fun i j => A i j + delta A U c p i * A p j

theorem pivot_entries (c p : Fin n) (hc : c.val=k)
    (pick : ∀ i, First (Candidate A k U) i ↔ i=p) (x y : Fin n) :
    (Mark m s 66 x y ↔ reduced A U c p x y=1) ∧ (Mark m s 71 x y ↔ reduced A U c p x y=2) := by
  classical
  have uniq (v : Fin n) : v.val=k ↔ v=c := by rw [← hc, Fin.ext_iff]
  have e1 (i j : Fin n) : Mark m s 27 i j ↔ ¬ U i ∧ A i c=1 := by
    simp [eligible_one h, uniq]
  have e2 (i j : Fin n) : Mark m s 28 i j ↔ ¬ U i ∧ A i c=2 := by
    simp [eligible_two h, uniq]
  have sel (i j : Fin n) : Mark m s 35 i j ↔ i=p := (pivot_bit h i j).trans (pick i)
  obtain ⟨unused, v, hv, nz⟩ := ((pick p).mpr rfl).1
  have heq := (uniq v).mp hv
  subst v
  have sign (i j : Fin n) : Mark m s 37 i j ↔ A p c=2 := by
    simp [row37, row36, sel, e2, unused]
  have pos (i j : Fin n) : Mark m s 45 i j ↔ Signed (A p c=2) (A p j=1) (A p j=2) := by
    simp [row45, row43, row44, row38, sign, row40, row39, row42, row41, sel, h.1, h.2.1, Signed]
  have neg (i j : Fin n) : Mark m s 48 i j ↔ Signed (A p c=2) (A p j=2) (A p j=1) := by
    simp [row48, row46, row47, row38, sign, row40, row39, row42, row41, sel, h.1, h.2.1, Signed]
  apply added_bits (A x y) (delta A U c p x * A p y) (h.1 x y) (h.2.1 x y)
  all_goals
    simp only [row54, row52, row53, row57, row55, row56, row50, row51, row49, e1, e2, sel, pos, neg]
    by_cases hu : U x <;> by_cases hx : x=p <;> simp [delta, hu, hx, unused, show (0 : ZMod 3) ≠ 2 by decide]
  · simpa only [Mix, neg_mul] using (mix_bits (A x c) (A p c) (A p y) nz).1
  · simpa only [Mix, neg_mul] using (mix_bits (A x c) (A p c) (A p y) nz).2

end Transitions

open Matrix

-- A kernel vector of the remaining system vanishes on the processed columns.
def Kernel {n : ℕ} (A : Mat n) (k : ℕ) (U : Fin n → Prop) :=
  ∃ v : Fin n → ZMod 3, v ≠ 0 ∧ (∀ j : Fin n, j.val < k → v j = 0) ∧
    ∀ i, ¬ U i → dotProduct (A i) v = 0

theorem initial_kernel {n : ℕ} (A : Mat n) :
    Kernel A 0 (fun _ => False) ↔ A.det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Kernel, Nat.not_lt_zero, false_implies, implies_true, not_false_eq_true,
    true_implies, true_and]
  constructor
  · rintro ⟨v, hv, eqs⟩
    exact ⟨v, hv, funext eqs⟩
  · rintro ⟨v, hv, eqs⟩
    exact ⟨v, hv, fun i => congrFun eqs i⟩

theorem finished_kernel {n k : ℕ} {A : Mat n} {U : Fin n → Prop} (hn : n ≤ k) :
    ¬ Kernel A k U := by
  rintro ⟨v, ne, zeroes, _⟩
  exact ne (funext fun j => zeroes j (lt_of_lt_of_le j.isLt hn))

theorem missing_kernel {n k : ℕ} {A : Mat n} {U : Fin n → Prop}
    (c : Fin n) (hc : c.val = k) (none : ¬ ∃ i, Candidate A k U i) : Kernel A k U := by
  refine ⟨Pi.single c 1, ?_, ?_, ?_⟩
  · intro hz
    have := congrFun hz c
    simp at this
  · intro j hj
    exact Pi.single_eq_of_ne (fun he => by subst j; omega) _
  · intro i hi
    rw [dotProduct_single, mul_one]
    exact Classical.byContradiction (fun hne => none ⟨i, hi, c, hc, hne⟩)

theorem pivot_kernel {n k : ℕ} (A : Mat n) (U : Fin n → Prop) (c p : Fin n)
    (hc : c.val = k) (hp : ¬ U p) (hnz : A p c ≠ 0) :
    Kernel A k U ↔ Kernel (reduced A U c p) (k+1) (fun i => U i ∨ i=p) := by
  classical
  let B := reduced A U c p
  have rowB (i : Fin n) : B i = A i + delta A U c p i • A p := rfl
  have mult (i : Fin n) (hi : ¬ (U i ∨ i=p)) : delta A U c p i = -(A i c / A p c) := by
    simp [delta, not_or.mp hi]
  have zeroB (i : Fin n) (hi : ¬ (U i ∨ i=p)) : B i c = 0 := by
    change A i c + delta A U c p i * A p c = 0
    rw [mult i hi]
    field_simp
    ring
  change Kernel A k U ↔ Kernel B (k+1) _
  constructor
  · rintro ⟨v, hv, early, eqs⟩
    let w := v - Pi.single c (v c)
    refine ⟨w, ?_, ?_, ?_⟩
    · intro he
      have vs := sub_eq_zero.mp he
      have pivot := eqs p hp
      -- A vector supported only at the pivot column violates the pivot equation.
      apply hv
      calc v = Pi.single c (v c) := vs
           _ = 0 := by
             have a : A p c * v c = 0 := (dotProduct_single (v := A p) (v c) c).symm.trans
               ((congrArg (dotProduct (A p)) vs).symm.trans pivot)
             simp [(mul_eq_zero.mp a).resolve_left hnz]
    · intro j hj
      by_cases hjc : j=c
      · subst j; simp [w]
      · have hval : j.val ≠ c.val := fun e => hjc (Fin.ext e)
        simp [w, Pi.single_eq_of_ne hjc, early j (by omega)]
    · intro i hi
      change dotProduct (B i) (v - Pi.single c (v c)) = 0
      rw [dotProduct_sub, dotProduct_single, zeroB i hi, zero_mul, sub_zero,
        rowB i, add_dotProduct, smul_dotProduct, eqs p hp, eqs i (not_or.mp hi).1]
      simp
  · rintro ⟨w, hw, early, eqs⟩
    -- Recover the discarded coordinate by solving the pivot row for it.
    let d := dotProduct (A p) w / A p c
    have wc : w c = 0 := early c (by omega)
    refine ⟨w - Pi.single c d, ?_, ?_, ?_⟩
    · intro he
      have we := sub_eq_zero.mp he
      have hd : d=0 := by simpa [wc] using (congrFun we c).symm
      exact hw (by simpa [hd] using we)
    · intro j hj
      have ne : j ≠ c := by intro he; subst j; omega
      simp [Pi.single_eq_of_ne ne, early j (by omega)]
    · intro i hi
      rw [dotProduct_sub, dotProduct_single]
      by_cases he : i=p
      · subst i
        dsimp [d]
        field_simp
        ring
      · have hnew := eqs i (not_or.mpr ⟨hi, he⟩)
        rw [rowB, add_dotProduct, smul_dotProduct, mult _ (not_or.mpr ⟨hi, he⟩),
          smul_eq_mul] at hnew
        dsimp [d]
        linear_combination hnew

def graph (n m : ℕ) : Mat n := Matrix.of fun u v : Fin n =>
  if adj m u.val v.val = true then (1 : ZMod 3) else 0

abbrev next (n m : ℕ) (s : List ℕ) := UniformTemplate.round n 2 m template s

-- A missing pivot records singularity permanently. Otherwise the residual kernel decides it.
def Good (n m k : ℕ) (s : List ℕ) :=
  ∃ (A : Mat n) (U : Fin n → Prop) (f : Prop), Reads m s A k U f ∧
    ((graph n m).det = 0 ↔ f ∨ Kernel A k U)

theorem initial_good (n m : ℕ) : Good n m 0 (template.map fun _ => 0) := by
  let s := template.map fun _ => 0
  have clear (i : ℕ) : getRel s i = 0 := by
    simp only [getRel, s, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases template[i - 1]? <;> rfl
  have empty (i : ℕ) (x y : Fin n) : ¬ Holds s i x y := by simp [Holds, clear]
  change Good n m 0 s
  refine ⟨graph n m, fun _ => False, False, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro x y
    · cases he : adj m x y <;> simp [row14, row11, row1, row13, row12, row10, empty, graph, he]
    · cases he : adj m x y <;> simp [row3, empty, graph, he, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 2 by decide]
    · simp [row4, empty]
    · simp [row5, empty]
    · simp [row6, empty]
  · simp [initial_kernel]

theorem read_next {n m k : ℕ} {s : List ℕ} {A : Mat n} {U : Fin n → Prop} {f : Prop}
    (entry : ∀ x y, (Mark m s 66 x y ↔ A x y=1) ∧ (Mark m s 71 x y ↔ A x y=2))
    (cols : ∀ x y : Fin n, Mark m s 72 x y ↔ y.val < k)
    (rows : ∀ x y, Mark m s 73 x y ↔ U x)
    (fail : ∀ x y : Fin n, Mark m s 79 x y ↔ f) : Reads m (next n m s) A k U f := by
  have ready (x y : Fin n) : Holds (next n m s) 78 x y := row78.mpr trivial
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro x y
  · simp only [row14, row11, row1, row13, row12, ready, true_and, not_true_eq_false,
      false_and, or_false, row2]
    exact (entry x y).1
  · exact row3.trans (entry x y).2
  · exact row4.trans (cols x y)
  · exact row5.trans (rows x y)
  · exact row6.trans (fail x y)

theorem good_step {n m k : ℕ} {s : List ℕ} (h : Good n m k s) :
    Good n m (k+1) (next n m s) := by
  classical
  obtain ⟨A, U, f, read, inv⟩ := h
  by_cases existsPivot : ∃ i, Candidate A k U i
  · obtain ⟨p, pick⟩ := first_exists existsPivot
    obtain ⟨unused, c, hc, nonzero⟩ := ((pick p).mpr rfl).1
    refine ⟨reduced A U c p, fun i => U i ∨ i=p, f, ?_, ?_⟩
    · apply read_next (pivot_entries read c p hc pick) (done_bit read)
      · intro x y
        rw [row73, read.2.2.2.1, pivot_bit read, pick]
      · intro x y
        simp [failure_bit read, existsPivot]
    · exact inv.trans (or_congr Iff.rfl (pivot_kernel A U c p hc unused nonzero))
  · let hasCol := ∃ c : Fin n, c.val = k
    refine ⟨A, U, f ∨ hasCol, ?_, ?_⟩
    · apply read_next (idle_entries read existsPivot) (done_bit read)
      · intro x y
        have idle : ¬ First (Candidate A k U) x := fun hp => existsPivot ⟨x, hp.1⟩
        simp [row73, read.2.2.2.1, pivot_bit read, idle]
      · intro x y
        simp [failure_bit read, existsPivot, hasCol]
    · rw [inv]
      by_cases hc : hasCol
      · obtain ⟨c, hc'⟩ := hc
        simp [show hasCol from ⟨c, hc'⟩, missing_kernel c hc' existsPivot]
      · have hn : n ≤ k := le_of_not_gt (fun hlt => hc ⟨⟨k, hlt⟩, rfl⟩)
        simp [hc, finished_kernel hn, finished_kernel (Nat.le_succ_of_le hn)]

theorem iter_good {n m : ℕ} (d : ℕ) {k : ℕ} {s : List ℕ} (h : Good n m k s) :
    Good n m (k+d) (iter n 2 m template d s) := by
  induction d generalizing s k with
  | zero => exact h
  | succ d ih =>
    rw [iter, show k + (d+1) = k+1+d by omega]
    exact ih (good_step h)

def Clean (n : ℕ) (s : List ℕ) := ∀ t, n^2 ≤ t → (getRel s 79).testBit t = false

theorem clean_step {n m : ℕ} {s : List ℕ} (h : Clean n s) : Clean n (next n m s) := by
  let o := next n m s
  have last : getRel o 79 = getRel o 6 ||| getRel o 77 :=
    row_eq n m s 79 (.or 6 77) rfl rfl (by decide)
  have latched : getRel o 6 = getRel s 79 := row_eq n m s 6 (.prev 79) rfl rfl (by decide)
  have fail : getRel o 77 = getRel o 74 &&& getRel o 76 :=
    row_eq n m s 77 (.and 74 76) rfl rfl (by decide)
  have col := row_eq n m s 74 (.ex 2 21) rfl rfl (by decide)
  intro t ht
  change (getRel o 79).testBit t = false
  rw [last, Nat.testBit_or, latched, h t ht, fail, Nat.testBit_and]
  change (false || ((getRel (next n m s) 74).testBit t && _)) = false
  rw [col]
  simp [evalRule, testBit_maskOf, not_lt.mpr ht]

theorem iter_clean {n m : ℕ} (d : ℕ) {s : List ℕ} (h : Clean n s) :
    Clean n (iter n 2 m template d s) := by
  induction d generalizing s with
  | zero => exact h
  | succ d ih => exact ih (clean_step h)

theorem exact_answer (n m : ℕ) (hn : 1 ≤ n) :
    answer n 2 m template = true ↔ (graph n m).det = 0 := by
  let d := template.length * n^2
  let s := template.map fun _ => 0
  let out := iter n 2 m template d s
  have initClean : Clean n s := by
    intro t _
    have z : getRel s 79 = 0 := rfl
    simp [z]
  have clean : Clean n out := iter_clean d initClean
  have hg : Good n m d out := by simpa only [Nat.zero_add, out, s] using iter_good d (initial_good n m)
  obtain ⟨A, U, f, read, inv⟩ := hg
  have hd : n ≤ d := by
    change n ≤ 79 * n^2
    nlinarith [Nat.mul_le_mul_left n hn]
  have decision (x y : Fin n) : Holds out 79 x y ↔ (graph n m).det=0 := by
    have h := row6.symm.trans (read.2.2.2.2 x y)
    simpa only [inv, finished_kernel hd, or_false] using h
  change (getRel out 79 == 2^(n^2)-1) = true ↔ _
  rw [beq_iff_eq]
  constructor
  · intro he
    let z : Fin n := ⟨0, hn⟩
    apply (decision z z).mp
    simp [Holds, he, Nat.testBit_two_pow_sub_one, pack_lt]
  · intro singular
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n^2
    · obtain ⟨x,y,rfl⟩ := pack_surj hn ht
      rw [decide_eq_true ht]
      exact (decision x y).mpr singular
    · simp [ht, clean t (not_lt.mp ht)]

end PEqualNP.Outside.L_lib_7515_aux

theorem PEqualNP.Outside.L_lib_7515 : let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 78, PEqualNP.UniformTemplate.Rule.prev 66, PEqualNP.UniformTemplate.Rule.prev 71, PEqualNP.UniformTemplate.Rule.prev 72, PEqualNP.UniformTemplate.Rule.prev 73, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 12 10, PEqualNP.UniformTemplate.Rule.or 11 13, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 7 15, PEqualNP.UniformTemplate.Rule.ex 2 16, PEqualNP.UniformTemplate.Rule.and 8 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.and 15 20, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 21 14, PEqualNP.UniformTemplate.Rule.ex 2 23, PEqualNP.UniformTemplate.Rule.and 21 3, PEqualNP.UniformTemplate.Rule.ex 2 25, PEqualNP.UniformTemplate.Rule.and 22 24, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.or 27 28, PEqualNP.UniformTemplate.Rule.and 7 29, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.and 9 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 29 34, PEqualNP.UniformTemplate.Rule.and 35 28, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 35 14, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 35 3, PEqualNP.UniformTemplate.Rule.ex 1 41, PEqualNP.UniformTemplate.Rule.and 38 40, PEqualNP.UniformTemplate.Rule.and 37 42, PEqualNP.UniformTemplate.Rule.or 43 44, PEqualNP.UniformTemplate.Rule.and 38 42, PEqualNP.UniformTemplate.Rule.and 37 40, PEqualNP.UniformTemplate.Rule.or 46 47, PEqualNP.UniformTemplate.Rule.not 35, PEqualNP.UniformTemplate.Rule.and 27 49, PEqualNP.UniformTemplate.Rule.and 28 49, PEqualNP.UniformTemplate.Rule.and 50 48, PEqualNP.UniformTemplate.Rule.and 51 45, PEqualNP.UniformTemplate.Rule.or 52 53, PEqualNP.UniformTemplate.Rule.and 50 45, PEqualNP.UniformTemplate.Rule.and 51 48, PEqualNP.UniformTemplate.Rule.or 55 56, PEqualNP.UniformTemplate.Rule.or 14 3, PEqualNP.UniformTemplate.Rule.not 58, PEqualNP.UniformTemplate.Rule.or 54 57, PEqualNP.UniformTemplate.Rule.not 60, PEqualNP.UniformTemplate.Rule.and 59 54, PEqualNP.UniformTemplate.Rule.and 14 61, PEqualNP.UniformTemplate.Rule.or 62 63, PEqualNP.UniformTemplate.Rule.and 3 57, PEqualNP.UniformTemplate.Rule.or 64 65, PEqualNP.UniformTemplate.Rule.and 59 57, PEqualNP.UniformTemplate.Rule.and 3 61, PEqualNP.UniformTemplate.Rule.or 67 68, PEqualNP.UniformTemplate.Rule.and 14 54, PEqualNP.UniformTemplate.Rule.or 69 70, PEqualNP.UniformTemplate.Rule.or 4 21, PEqualNP.UniformTemplate.Rule.or 5 35, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 75, PEqualNP.UniformTemplate.Rule.and 74 76, PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.or 6 77]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    (PEqualNP.UniformTemplate.answer n 2 m T = true ↔
      (Matrix.of (fun u v : Fin n =>
        if PEqualNP.UniformTemplate.adj m u.val v.val = true then (1 : ZMod 3) else (0 : ZMod 3))).det = (0 : ZMod 3))) := by
  exact ⟨by decide, PEqualNP.Outside.L_lib_7515_aux.exact_answer⟩
