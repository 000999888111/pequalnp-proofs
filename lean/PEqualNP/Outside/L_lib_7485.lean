import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7485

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
  [.prev 37, .prev 60, .prev 66, .prev 83, .prev 80, .prev 226, .prev 236, .prev 244, .prev 246, .prev 248, .prev 249, .prev 250, .eq 1 2, .eq 1 3, .eq 2 3, .lt 2 1, .E 1 2, .or 2 13, .or 3 17, .ex 1 1, .and 13 1, .ex 1 21, .and 22 16, .ex 2 23, .ex 1 24, .not 25, .or 24 26, .and 13 27, .ex 1 28, .and 29 16, .ex 2 30, .not 31, .and 27 32, .and 5 1, .not 5, .and 35 33, .or 34 36, .and 33 19, .ex 1 38, .and 13 39, .ex 2 40, .and 15 39, .ex 2 42, .and 15 18, .ex 2 44, .and 14 18, .ex 1 46, .and 15 19, .ex 2 48, .and 14 19, .ex 1 50, .and 45 47, .ex 3 52, .and 49 51, .and 43 54, .ex 3 55, .and 41 39, .and 57 56, .or 53 58, .or 18 59, .and 45 51, .ex 3 61, .and 49 47, .ex 3 63, .or 62 64, .or 19 65, .not 2, .and 60 67, .ex 1 68, .ex 2 69, .not 3, .and 66 71, .ex 1 72, .ex 2 73, .or 70 74, .or 4 75, .and 20 26, .not 76, .and 77 78, .or 5 79, .not 80, .and 81 25, .and 82 76, .and 13 66, .ex 1 84, .ex 2 85, .not 86, .not 9, .and 87 88, .and 5 89, .or 6 7, .or 6 8, .or 7 8, .or 91 8, .not 94, .and 13 6, .ex 1 96, .and 66 97, .ex 2 98, .and 13 7, .ex 1 100, .and 66 101, .ex 2 102, .and 13 8, .ex 1 104, .and 66 105, .ex 2 106, .and 99 103, .and 99 107, .and 103 107, .and 108 107, .and 95 111, .or 108 109, .or 113 110, .and 95 114, .or 99 103, .or 116 107, .and 95 117, .ex 1 112, .ex 1 115, .ex 1 118, .not 119, .and 122 115, .or 112 123, .not 120, .and 125 118, .not 121, .and 127 95, .or 126 128, .or 124 129, .and 13 130, .ex 1 131, .and 132 16, .ex 2 133, .not 134, .and 130 135, .and 90 136, .and 13 137, .ex 1 138, .and 60 139, .ex 2 140, .not 99, .and 141 142, .not 103, .and 99 144, .and 141 145, .not 107, .and 108 147, .and 141 148, .and 141 111, .ex 1 150, .and 13 150, .ex 1 152, .and 66 153, .ex 2 154, .and 155 6, .and 155 7, .and 155 8, .or 10 156, .and 13 10, .ex 1 160, .and 66 161, .ex 2 162, .and 91 163, .or 159 164, .not 10, .and 165 166, .ex 1 167, .or 11 156, .and 13 11, .ex 1 170, .and 66 171, .ex 2 172, .and 92 173, .or 169 174, .not 11, .and 175 176, .ex 1 177, .or 12 157, .and 13 12, .ex 1 180, .and 66 181, .ex 2 182, .and 93 183, .or 179 184, .not 12, .and 185 186, .ex 1 187, .or 168 178, .or 189 188, .not 190, .and 151 191, .and 10 157, .ex 1 193, .not 194, .and 192 195, .not 196, .and 192 197, .and 11 158, .ex 1 199, .not 200, .and 198 201, .not 202, .and 197 203, .and 192 204, .and 12 158, .ex 1 206, .not 207, .and 205 208, .not 209, .and 204 210, .and 192 211, .and 196 10, .and 202 11, .and 209 12, .or 213 214, .not 216, .and 6 217, .and 7 213, .or 218 219, .and 8 214, .or 220 221, .or 196 202, .and 223 150, .or 143 224, .or 222 225, .or 213 215, .not 227, .and 7 228, .and 6 213, .or 229 230, .and 8 215, .or 231 232, .and 209 150, .or 146 234, .or 233 235, .or 214 215, .not 237, .and 8 238, .and 6 214, .or 239 240, .and 7 215, .or 241 242, .or 243 149, .or 212 86, .or 9 245, .and 151 190, .and 247 165, .and 247 175, .and 247 185, .not 246, .or 226 236, .or 252 244, .and 251 253]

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

section
variable {n m : ℕ} {s o : List ℕ} {i j k : ℕ} {x y z : Fin n}

theorem bit_prev (h : getRel o i = evalRule n 3 m s o (.prev j)) :
    Holds o i x y z ↔ Holds s j x y z := by
  unfold Holds; rw [h]; rfl

theorem bit_and (h : getRel o i = evalRule n 3 m s o (.and j k)) :
    Holds o i x y z ↔ Holds o j x y z ∧ Holds o k x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem bit_or (h : getRel o i = evalRule n 3 m s o (.or j k)) :
    Holds o i x y z ↔ Holds o j x y z ∨ Holds o k x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem bit_not (h : getRel o i = evalRule n 3 m s o (.not j)) :
    Holds o i x y z ↔ ¬ Holds o j x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pack_lt]

theorem bit_edge (h : getRel o i = evalRule n 3 m s o (.E 1 2)) :
    Holds o i x y z ↔ adj m x y = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_less (h : getRel o i = evalRule n 3 m s o (.lt 2 1)) :
    Holds o i x y z ↔ y < x := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq12 (h : getRel o i = evalRule n 3 m s o (.eq 1 2)) :
    Holds o i x y z ↔ x = y := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_eq13 (h : getRel o i = evalRule n 3 m s o (.eq 1 3)) :
    Holds o i x y z ↔ x = z := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_eq23 (h : getRel o i = evalRule n 3 m s o (.eq 2 3)) :
    Holds o i x y z ↔ y = z := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_ex1 (h : getRel o i = evalRule n 3 m s o (.ex 1 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j v y z := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace1]

theorem bit_ex2 (h : getRel o i = evalRule n 3 m s o (.ex 2 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x v z := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace2]

theorem bit_ex3 (h : getRel o i = evalRule n 3 m s o (.ex 3 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x y v := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace3]

end

abbrev Mark {n : ℕ} (m : ℕ) (s : List ℕ) (i : ℕ) (x y z : Fin n) :=
  Holds (UniformTemplate.round n 3 m template s) i x y z

structure Ab (n : ℕ) where
  piv : Fin n → Prop
  e60 : Fin n → Fin n → Prop
  e66 : Fin n → Fin n → Prop
  f80 : Prop
  f83 : Prop
  f246 : Prop
  c1 : Fin n → Prop
  c2 : Fin n → Prop
  c3 : Fin n → Prop
  k1 : Fin n → Prop
  k2 : Fin n → Prop
  k3 : Fin n → Prop

structure Rep {n : ℕ} (s : List ℕ) (A : Ab n) : Prop where
  piv : ∀ x y z : Fin n, Holds s 37 x y z ↔ A.piv x
  e60 : ∀ x y z : Fin n, Holds s 60 x y z ↔ A.e60 x y
  e66 : ∀ x y z : Fin n, Holds s 66 x y z ↔ A.e66 x y
  f80 : ∀ x y z : Fin n, Holds s 80 x y z ↔ A.f80
  f83 : ∀ x y z : Fin n, Holds s 83 x y z ↔ A.f83
  f246 : ∀ x y z : Fin n, Holds s 246 x y z ↔ A.f246
  c1 : ∀ x y z : Fin n, Holds s 226 x y z ↔ A.c1 x
  c2 : ∀ x y z : Fin n, Holds s 236 x y z ↔ A.c2 x
  c3 : ∀ x y z : Fin n, Holds s 244 x y z ↔ A.c3 x
  k1 : ∀ x y z : Fin n, Holds s 248 x y z ↔ A.k1 x
  k2 : ∀ x y z : Fin n, Holds s 249 x y z ↔ A.k2 x
  k3 : ∀ x y z : Fin n, Holds s 250 x y z ↔ A.k3 x

section
variable {n : ℕ}
def G1 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := A.piv x
def G2 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := A.e60 x y
def G3 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := A.e66 x y
def G4 (m : ℕ) (A : Ab n) : Prop := A.f83
def G5 (m : ℕ) (A : Ab n) : Prop := A.f80
def G6 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := A.c1 x
def G7 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := A.c2 x
def G8 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := A.c3 x
def G9 (m : ℕ) (A : Ab n) : Prop := A.f246
def G10 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := A.k1 x
def G11 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := A.k2 x
def G12 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := A.k3 x
def G13 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := x = y
def G14 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := x = z
def G15 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := y = z
def G16 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := y < x
def G17 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := adj m x y = true
def G18 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G2 m A x y) ∨ (G13 m A x y)
def G19 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G3 m A x y) ∨ (G17 m A x y)
def G20 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G1 m A v)
def G21 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G1 m A x)
def G22 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G1 m A y)
def G23 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G22 m A y) ∧ (G16 m A x y)
def G24 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G23 m A x v)
def G25 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G24 m A v)
def G26 (m : ℕ) (A : Ab n) : Prop := ¬ (G25 m A)
def G27 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G24 m A x) ∨ (G26 m A)
def G28 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G27 m A x)
def G29 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G27 m A y)
def G30 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G29 m A y) ∧ (G16 m A x y)
def G31 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G30 m A x v)
def G32 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G31 m A x)
def G33 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G27 m A x) ∧ (G32 m A x)
def G34 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G5 m A) ∧ (G1 m A x)
def G35 (m : ℕ) (A : Ab n) : Prop := ¬ (G5 m A)
def G36 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G35 m A) ∧ (G33 m A x)
def G37 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G34 m A x) ∨ (G36 m A x)
def G38 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G33 m A x) ∧ (G19 m A x y)
def G39 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := ∃ v : Fin n, (G38 m A v y)
def G40 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G39 m A y)
def G41 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G39 m A x)
def G42 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := (G15 m A y z) ∧ (G39 m A y)
def G43 (m : ℕ) (A : Ab n) (z : Fin n) : Prop := (G39 m A z)
def G44 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G15 m A y z) ∧ (G18 m A x y)
def G45 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G18 m A x z)
def G46 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G14 m A x z) ∧ (G18 m A x y)
def G47 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := (G18 m A z y)
def G48 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G15 m A y z) ∧ (G19 m A x y)
def G49 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G19 m A x z)
def G50 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G14 m A x z) ∧ (G19 m A x y)
def G51 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := (G19 m A z y)
def G52 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G45 m A x z) ∧ (G47 m A y z)
def G53 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G52 m A x y v)
def G54 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G49 m A x z) ∧ (G51 m A y z)
def G55 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G43 m A z) ∧ (G54 m A x y z)
def G56 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G55 m A x y v)
def G57 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G41 m A x) ∧ (G39 m A y)
def G58 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G57 m A x y) ∧ (G56 m A x y)
def G59 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G53 m A x y) ∨ (G58 m A x y)
def G60 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G18 m A x y) ∨ (G59 m A x y)
def G61 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G45 m A x z) ∧ (G51 m A y z)
def G62 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G61 m A x y v)
def G63 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G49 m A x z) ∧ (G47 m A y z)
def G64 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G63 m A x y v)
def G65 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G62 m A x y) ∨ (G64 m A x y)
def G66 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G19 m A x y) ∨ (G65 m A x y)
def G67 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ¬ (G2 m A x y)
def G68 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G60 m A x y) ∧ (G67 m A x y)
def G69 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := ∃ v : Fin n, (G68 m A v y)
def G70 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G69 m A v)
def G71 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ¬ (G3 m A x y)
def G72 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G66 m A x y) ∧ (G71 m A x y)
def G73 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := ∃ v : Fin n, (G72 m A v y)
def G74 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G73 m A v)
def G75 (m : ℕ) (A : Ab n) : Prop := (G70 m A) ∨ (G74 m A)
def G76 (m : ℕ) (A : Ab n) : Prop := (G4 m A) ∨ (G75 m A)
def G77 (m : ℕ) (A : Ab n) : Prop := (G20 m A) ∧ (G26 m A)
def G78 (m : ℕ) (A : Ab n) : Prop := ¬ (G76 m A)
def G79 (m : ℕ) (A : Ab n) : Prop := (G77 m A) ∧ (G78 m A)
def G80 (m : ℕ) (A : Ab n) : Prop := (G5 m A) ∨ (G79 m A)
def G81 (m : ℕ) (A : Ab n) : Prop := ¬ (G80 m A)
def G82 (m : ℕ) (A : Ab n) : Prop := (G81 m A) ∧ (G25 m A)
def G83 (m : ℕ) (A : Ab n) : Prop := (G82 m A) ∧ (G76 m A)
def G84 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G66 m A x y)
def G85 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G66 m A y y)
def G86 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G85 m A v)
def G87 (m : ℕ) (A : Ab n) : Prop := ¬ (G86 m A)
def G88 (m : ℕ) (A : Ab n) : Prop := ¬ (G9 m A)
def G89 (m : ℕ) (A : Ab n) : Prop := (G87 m A) ∧ (G88 m A)
def G90 (m : ℕ) (A : Ab n) : Prop := (G5 m A) ∧ (G89 m A)
def G91 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G6 m A x) ∨ (G7 m A x)
def G92 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G6 m A x) ∨ (G8 m A x)
def G93 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G7 m A x) ∨ (G8 m A x)
def G94 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G91 m A x) ∨ (G8 m A x)
def G95 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G94 m A x)
def G96 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G6 m A x)
def G97 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G6 m A y)
def G98 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G66 m A x y) ∧ (G97 m A y)
def G99 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G98 m A x v)
def G100 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G7 m A x)
def G101 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G7 m A y)
def G102 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G66 m A x y) ∧ (G101 m A y)
def G103 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G102 m A x v)
def G104 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G8 m A x)
def G105 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G8 m A y)
def G106 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G66 m A x y) ∧ (G105 m A y)
def G107 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G106 m A x v)
def G108 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G99 m A x) ∧ (G103 m A x)
def G109 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G99 m A x) ∧ (G107 m A x)
def G110 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G103 m A x) ∧ (G107 m A x)
def G111 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G108 m A x) ∧ (G107 m A x)
def G112 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G95 m A x) ∧ (G111 m A x)
def G113 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G108 m A x) ∨ (G109 m A x)
def G114 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G113 m A x) ∨ (G110 m A x)
def G115 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G95 m A x) ∧ (G114 m A x)
def G116 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G99 m A x) ∨ (G103 m A x)
def G117 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G116 m A x) ∨ (G107 m A x)
def G118 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G95 m A x) ∧ (G117 m A x)
def G119 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G112 m A v)
def G120 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G115 m A v)
def G121 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G118 m A v)
def G122 (m : ℕ) (A : Ab n) : Prop := ¬ (G119 m A)
def G123 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G122 m A) ∧ (G115 m A x)
def G124 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G112 m A x) ∨ (G123 m A x)
def G125 (m : ℕ) (A : Ab n) : Prop := ¬ (G120 m A)
def G126 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G125 m A) ∧ (G118 m A x)
def G127 (m : ℕ) (A : Ab n) : Prop := ¬ (G121 m A)
def G128 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G127 m A) ∧ (G95 m A x)
def G129 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G126 m A x) ∨ (G128 m A x)
def G130 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G124 m A x) ∨ (G129 m A x)
def G131 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G130 m A x)
def G132 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G130 m A y)
def G133 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G132 m A y) ∧ (G16 m A x y)
def G134 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G133 m A x v)
def G135 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G134 m A x)
def G136 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G130 m A x) ∧ (G135 m A x)
def G137 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G90 m A) ∧ (G136 m A x)
def G138 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G137 m A x)
def G139 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G137 m A y)
def G140 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G60 m A x y) ∧ (G139 m A y)
def G141 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G140 m A x v)
def G142 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G99 m A x)
def G143 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G141 m A x) ∧ (G142 m A x)
def G144 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G103 m A x)
def G145 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G99 m A x) ∧ (G144 m A x)
def G146 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G141 m A x) ∧ (G145 m A x)
def G147 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G107 m A x)
def G148 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G108 m A x) ∧ (G147 m A x)
def G149 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G141 m A x) ∧ (G148 m A x)
def G150 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G141 m A x) ∧ (G111 m A x)
def G151 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G150 m A v)
def G152 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G150 m A x)
def G153 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G150 m A y)
def G154 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G66 m A x y) ∧ (G153 m A y)
def G155 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G154 m A x v)
def G156 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G155 m A x) ∧ (G6 m A x)
def G157 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G155 m A x) ∧ (G7 m A x)
def G158 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G155 m A x) ∧ (G8 m A x)
def G159 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G10 m A x) ∨ (G156 m A x)
def G160 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G10 m A x)
def G161 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G10 m A y)
def G162 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G66 m A x y) ∧ (G161 m A y)
def G163 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G162 m A x v)
def G164 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G91 m A x) ∧ (G163 m A x)
def G165 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G159 m A x) ∨ (G164 m A x)
def G166 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G10 m A x)
def G167 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G165 m A x) ∧ (G166 m A x)
def G168 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G167 m A v)
def G169 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G11 m A x) ∨ (G156 m A x)
def G170 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G11 m A x)
def G171 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G11 m A y)
def G172 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G66 m A x y) ∧ (G171 m A y)
def G173 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G172 m A x v)
def G174 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G92 m A x) ∧ (G173 m A x)
def G175 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G169 m A x) ∨ (G174 m A x)
def G176 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G11 m A x)
def G177 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G175 m A x) ∧ (G176 m A x)
def G178 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G177 m A v)
def G179 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G12 m A x) ∨ (G157 m A x)
def G180 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G13 m A x y) ∧ (G12 m A x)
def G181 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G12 m A y)
def G182 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G66 m A x y) ∧ (G181 m A y)
def G183 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G182 m A x v)
def G184 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G93 m A x) ∧ (G183 m A x)
def G185 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G179 m A x) ∨ (G184 m A x)
def G186 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G12 m A x)
def G187 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G185 m A x) ∧ (G186 m A x)
def G188 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G187 m A v)
def G189 (m : ℕ) (A : Ab n) : Prop := (G168 m A) ∨ (G178 m A)
def G190 (m : ℕ) (A : Ab n) : Prop := (G189 m A) ∨ (G188 m A)
def G191 (m : ℕ) (A : Ab n) : Prop := ¬ (G190 m A)
def G192 (m : ℕ) (A : Ab n) : Prop := (G151 m A) ∧ (G191 m A)
def G193 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G10 m A x) ∧ (G157 m A x)
def G194 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G193 m A v)
def G195 (m : ℕ) (A : Ab n) : Prop := ¬ (G194 m A)
def G196 (m : ℕ) (A : Ab n) : Prop := (G192 m A) ∧ (G195 m A)
def G197 (m : ℕ) (A : Ab n) : Prop := ¬ (G196 m A)
def G198 (m : ℕ) (A : Ab n) : Prop := (G192 m A) ∧ (G197 m A)
def G199 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G11 m A x) ∧ (G158 m A x)
def G200 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G199 m A v)
def G201 (m : ℕ) (A : Ab n) : Prop := ¬ (G200 m A)
def G202 (m : ℕ) (A : Ab n) : Prop := (G198 m A) ∧ (G201 m A)
def G203 (m : ℕ) (A : Ab n) : Prop := ¬ (G202 m A)
def G204 (m : ℕ) (A : Ab n) : Prop := (G197 m A) ∧ (G203 m A)
def G205 (m : ℕ) (A : Ab n) : Prop := (G192 m A) ∧ (G204 m A)
def G206 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G12 m A x) ∧ (G158 m A x)
def G207 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G206 m A v)
def G208 (m : ℕ) (A : Ab n) : Prop := ¬ (G207 m A)
def G209 (m : ℕ) (A : Ab n) : Prop := (G205 m A) ∧ (G208 m A)
def G210 (m : ℕ) (A : Ab n) : Prop := ¬ (G209 m A)
def G211 (m : ℕ) (A : Ab n) : Prop := (G204 m A) ∧ (G210 m A)
def G212 (m : ℕ) (A : Ab n) : Prop := (G192 m A) ∧ (G211 m A)
def G213 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G196 m A) ∧ (G10 m A x)
def G214 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G202 m A) ∧ (G11 m A x)
def G215 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G209 m A) ∧ (G12 m A x)
def G216 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G213 m A x) ∨ (G214 m A x)
def G217 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G216 m A x)
def G218 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G6 m A x) ∧ (G217 m A x)
def G219 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G7 m A x) ∧ (G213 m A x)
def G220 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G218 m A x) ∨ (G219 m A x)
def G221 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G8 m A x) ∧ (G214 m A x)
def G222 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G220 m A x) ∨ (G221 m A x)
def G223 (m : ℕ) (A : Ab n) : Prop := (G196 m A) ∨ (G202 m A)
def G224 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G223 m A) ∧ (G150 m A x)
def G225 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G143 m A x) ∨ (G224 m A x)
def G226 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G222 m A x) ∨ (G225 m A x)
def G227 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G213 m A x) ∨ (G215 m A x)
def G228 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G227 m A x)
def G229 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G7 m A x) ∧ (G228 m A x)
def G230 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G6 m A x) ∧ (G213 m A x)
def G231 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G229 m A x) ∨ (G230 m A x)
def G232 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G8 m A x) ∧ (G215 m A x)
def G233 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G231 m A x) ∨ (G232 m A x)
def G234 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G209 m A) ∧ (G150 m A x)
def G235 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G146 m A x) ∨ (G234 m A x)
def G236 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G233 m A x) ∨ (G235 m A x)
def G237 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G214 m A x) ∨ (G215 m A x)
def G238 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G237 m A x)
def G239 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G8 m A x) ∧ (G238 m A x)
def G240 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G6 m A x) ∧ (G214 m A x)
def G241 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G239 m A x) ∨ (G240 m A x)
def G242 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G7 m A x) ∧ (G215 m A x)
def G243 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G241 m A x) ∨ (G242 m A x)
def G244 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G243 m A x) ∨ (G149 m A x)
def G245 (m : ℕ) (A : Ab n) : Prop := (G212 m A) ∨ (G86 m A)
def G246 (m : ℕ) (A : Ab n) : Prop := (G9 m A) ∨ (G245 m A)
def G247 (m : ℕ) (A : Ab n) : Prop := (G151 m A) ∧ (G190 m A)
def G248 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G247 m A) ∧ (G165 m A x)
def G249 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G247 m A) ∧ (G175 m A x)
def G250 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G247 m A) ∧ (G185 m A x)
def G251 (m : ℕ) (A : Ab n) : Prop := ¬ (G246 m A)
def G252 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G226 m A x) ∨ (G236 m A x)
def G253 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G252 m A x) ∨ (G244 m A x)
def G254 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G251 m A) ∧ (G253 m A x)

end

section
variable {n m : ℕ} {s : List ℕ} {A : Ab n}

set_option maxRecDepth 20000 in
theorem S1 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 1 x y z ↔ G1 m A x := by
  exact (bit_prev (row_eq n m s 1 (.prev 37) rfl rfl (by decide))).trans (hR.piv x y z)

set_option maxRecDepth 20000 in
theorem S2 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 2 x y z ↔ G2 m A x y := by
  exact (bit_prev (row_eq n m s 2 (.prev 60) rfl rfl (by decide))).trans (hR.e60 x y z)

set_option maxRecDepth 20000 in
theorem S3 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 3 x y z ↔ G3 m A x y := by
  exact (bit_prev (row_eq n m s 3 (.prev 66) rfl rfl (by decide))).trans (hR.e66 x y z)

set_option maxRecDepth 20000 in
theorem S4 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 4 x y z ↔ G4 m A := by
  exact (bit_prev (row_eq n m s 4 (.prev 83) rfl rfl (by decide))).trans (hR.f83 x y z)

set_option maxRecDepth 20000 in
theorem S5 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 5 x y z ↔ G5 m A := by
  exact (bit_prev (row_eq n m s 5 (.prev 80) rfl rfl (by decide))).trans (hR.f80 x y z)

set_option maxRecDepth 20000 in
theorem S6 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 6 x y z ↔ G6 m A x := by
  exact (bit_prev (row_eq n m s 6 (.prev 226) rfl rfl (by decide))).trans (hR.c1 x y z)

set_option maxRecDepth 20000 in
theorem S7 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 7 x y z ↔ G7 m A x := by
  exact (bit_prev (row_eq n m s 7 (.prev 236) rfl rfl (by decide))).trans (hR.c2 x y z)

set_option maxRecDepth 20000 in
theorem S8 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 8 x y z ↔ G8 m A x := by
  exact (bit_prev (row_eq n m s 8 (.prev 244) rfl rfl (by decide))).trans (hR.c3 x y z)

set_option maxRecDepth 20000 in
theorem S9 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 9 x y z ↔ G9 m A := by
  exact (bit_prev (row_eq n m s 9 (.prev 246) rfl rfl (by decide))).trans (hR.f246 x y z)

set_option maxRecDepth 20000 in
theorem S10 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 10 x y z ↔ G10 m A x := by
  exact (bit_prev (row_eq n m s 10 (.prev 248) rfl rfl (by decide))).trans (hR.k1 x y z)

set_option maxRecDepth 20000 in
theorem S11 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 11 x y z ↔ G11 m A x := by
  exact (bit_prev (row_eq n m s 11 (.prev 249) rfl rfl (by decide))).trans (hR.k2 x y z)

set_option maxRecDepth 20000 in
theorem S12 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 12 x y z ↔ G12 m A x := by
  exact (bit_prev (row_eq n m s 12 (.prev 250) rfl rfl (by decide))).trans (hR.k3 x y z)

set_option maxRecDepth 20000 in
theorem S13 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 13 x y z ↔ G13 m A x y := by
  refine (bit_eq12 (row_eq n m s 13 (.eq 1 2) rfl rfl (by decide))).trans ?_
  rfl

set_option maxRecDepth 20000 in
theorem S14 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 14 x y z ↔ G14 m A x z := by
  refine (bit_eq13 (row_eq n m s 14 (.eq 1 3) rfl rfl (by decide))).trans ?_
  rfl

set_option maxRecDepth 20000 in
theorem S15 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 15 x y z ↔ G15 m A y z := by
  refine (bit_eq23 (row_eq n m s 15 (.eq 2 3) rfl rfl (by decide))).trans ?_
  rfl

set_option maxRecDepth 20000 in
theorem S16 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 16 x y z ↔ G16 m A x y := by
  refine (bit_less (row_eq n m s 16 (.lt 2 1) rfl rfl (by decide))).trans ?_
  rfl

set_option maxRecDepth 20000 in
theorem S17 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 17 x y z ↔ G17 m A x y := by
  refine (bit_edge (row_eq n m s 17 (.E 1 2) rfl rfl (by decide))).trans ?_
  rfl

set_option maxRecDepth 20000 in
theorem S18 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 18 x y z ↔ G18 m A x y := by
  refine (bit_or (row_eq n m s 18 (.or 2 13) rfl rfl (by decide))).trans ?_
  simp only [S2 hR, S13 hR, G18]

set_option maxRecDepth 20000 in
theorem S19 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 19 x y z ↔ G19 m A x y := by
  refine (bit_or (row_eq n m s 19 (.or 3 17) rfl rfl (by decide))).trans ?_
  simp only [S3 hR, S17 hR, G19]

set_option maxRecDepth 20000 in
theorem S20 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 20 x y z ↔ G20 m A := by
  refine (bit_ex1 (row_eq n m s 20 (.ex 1 1) rfl rfl (by decide))).trans ?_
  simp only [S1 hR, G20]

set_option maxRecDepth 20000 in
theorem S21 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 21 x y z ↔ G21 m A x y := by
  refine (bit_and (row_eq n m s 21 (.and 13 1) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S1 hR, G21]

set_option maxRecDepth 20000 in
theorem S22 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 22 x y z ↔ G22 m A y := by
  refine (bit_ex1 (row_eq n m s 22 (.ex 1 21) rfl rfl (by decide))).trans ?_
  simp only [S21 hR, G22, G21, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S23 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 23 x y z ↔ G23 m A x y := by
  refine (bit_and (row_eq n m s 23 (.and 22 16) rfl rfl (by decide))).trans ?_
  simp only [S22 hR, S16 hR, G23]

set_option maxRecDepth 20000 in
theorem S24 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 24 x y z ↔ G24 m A x := by
  refine (bit_ex2 (row_eq n m s 24 (.ex 2 23) rfl rfl (by decide))).trans ?_
  simp only [S23 hR, G24]

set_option maxRecDepth 20000 in
theorem S25 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 25 x y z ↔ G25 m A := by
  refine (bit_ex1 (row_eq n m s 25 (.ex 1 24) rfl rfl (by decide))).trans ?_
  simp only [S24 hR, G25]

set_option maxRecDepth 20000 in
theorem S26 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 26 x y z ↔ G26 m A := by
  refine (bit_not (row_eq n m s 26 (.not 25) rfl rfl (by decide))).trans ?_
  simp only [S25 hR, G26]

set_option maxRecDepth 20000 in
theorem S27 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 27 x y z ↔ G27 m A x := by
  refine (bit_or (row_eq n m s 27 (.or 24 26) rfl rfl (by decide))).trans ?_
  simp only [S24 hR, S26 hR, G27]

set_option maxRecDepth 20000 in
theorem S28 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 28 x y z ↔ G28 m A x y := by
  refine (bit_and (row_eq n m s 28 (.and 13 27) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S27 hR, G28]

set_option maxRecDepth 20000 in
theorem S29 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 29 x y z ↔ G29 m A y := by
  refine (bit_ex1 (row_eq n m s 29 (.ex 1 28) rfl rfl (by decide))).trans ?_
  simp only [S28 hR, G29, G28, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S30 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 30 x y z ↔ G30 m A x y := by
  refine (bit_and (row_eq n m s 30 (.and 29 16) rfl rfl (by decide))).trans ?_
  simp only [S29 hR, S16 hR, G30]

set_option maxRecDepth 20000 in
theorem S31 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 31 x y z ↔ G31 m A x := by
  refine (bit_ex2 (row_eq n m s 31 (.ex 2 30) rfl rfl (by decide))).trans ?_
  simp only [S30 hR, G31]

set_option maxRecDepth 20000 in
theorem S32 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 32 x y z ↔ G32 m A x := by
  refine (bit_not (row_eq n m s 32 (.not 31) rfl rfl (by decide))).trans ?_
  simp only [S31 hR, G32]

set_option maxRecDepth 20000 in
theorem S33 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 33 x y z ↔ G33 m A x := by
  refine (bit_and (row_eq n m s 33 (.and 27 32) rfl rfl (by decide))).trans ?_
  simp only [S27 hR, S32 hR, G33]

set_option maxRecDepth 20000 in
theorem S34 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 34 x y z ↔ G34 m A x := by
  refine (bit_and (row_eq n m s 34 (.and 5 1) rfl rfl (by decide))).trans ?_
  simp only [S5 hR, S1 hR, G34]

set_option maxRecDepth 20000 in
theorem S35 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 35 x y z ↔ G35 m A := by
  refine (bit_not (row_eq n m s 35 (.not 5) rfl rfl (by decide))).trans ?_
  simp only [S5 hR, G35]

set_option maxRecDepth 20000 in
theorem S36 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 36 x y z ↔ G36 m A x := by
  refine (bit_and (row_eq n m s 36 (.and 35 33) rfl rfl (by decide))).trans ?_
  simp only [S35 hR, S33 hR, G36]

set_option maxRecDepth 20000 in
theorem S37 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 37 x y z ↔ G37 m A x := by
  refine (bit_or (row_eq n m s 37 (.or 34 36) rfl rfl (by decide))).trans ?_
  simp only [S34 hR, S36 hR, G37]

set_option maxRecDepth 20000 in
theorem S38 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 38 x y z ↔ G38 m A x y := by
  refine (bit_and (row_eq n m s 38 (.and 33 19) rfl rfl (by decide))).trans ?_
  simp only [S33 hR, S19 hR, G38]

set_option maxRecDepth 20000 in
theorem S39 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 39 x y z ↔ G39 m A y := by
  refine (bit_ex1 (row_eq n m s 39 (.ex 1 38) rfl rfl (by decide))).trans ?_
  simp only [S38 hR, G39]

set_option maxRecDepth 20000 in
theorem S40 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 40 x y z ↔ G40 m A x y := by
  refine (bit_and (row_eq n m s 40 (.and 13 39) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S39 hR, G40]

set_option maxRecDepth 20000 in
theorem S41 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 41 x y z ↔ G41 m A x := by
  refine (bit_ex2 (row_eq n m s 41 (.ex 2 40) rfl rfl (by decide))).trans ?_
  simp only [S40 hR, G41, G40, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S42 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 42 x y z ↔ G42 m A y z := by
  refine (bit_and (row_eq n m s 42 (.and 15 39) rfl rfl (by decide))).trans ?_
  simp only [S15 hR, S39 hR, G42]

set_option maxRecDepth 20000 in
theorem S43 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 43 x y z ↔ G43 m A z := by
  refine (bit_ex2 (row_eq n m s 43 (.ex 2 42) rfl rfl (by decide))).trans ?_
  simp only [S42 hR, G43, G42, G15, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S44 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 44 x y z ↔ G44 m A x y z := by
  refine (bit_and (row_eq n m s 44 (.and 15 18) rfl rfl (by decide))).trans ?_
  simp only [S15 hR, S18 hR, G44]

set_option maxRecDepth 20000 in
theorem S45 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 45 x y z ↔ G45 m A x z := by
  refine (bit_ex2 (row_eq n m s 45 (.ex 2 44) rfl rfl (by decide))).trans ?_
  simp only [S44 hR, G45, G44, G15, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S46 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 46 x y z ↔ G46 m A x y z := by
  refine (bit_and (row_eq n m s 46 (.and 14 18) rfl rfl (by decide))).trans ?_
  simp only [S14 hR, S18 hR, G46]

set_option maxRecDepth 20000 in
theorem S47 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 47 x y z ↔ G47 m A y z := by
  refine (bit_ex1 (row_eq n m s 47 (.ex 1 46) rfl rfl (by decide))).trans ?_
  simp only [S46 hR, G47, G46, G14, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S48 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 48 x y z ↔ G48 m A x y z := by
  refine (bit_and (row_eq n m s 48 (.and 15 19) rfl rfl (by decide))).trans ?_
  simp only [S15 hR, S19 hR, G48]

set_option maxRecDepth 20000 in
theorem S49 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 49 x y z ↔ G49 m A x z := by
  refine (bit_ex2 (row_eq n m s 49 (.ex 2 48) rfl rfl (by decide))).trans ?_
  simp only [S48 hR, G49, G48, G15, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S50 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 50 x y z ↔ G50 m A x y z := by
  refine (bit_and (row_eq n m s 50 (.and 14 19) rfl rfl (by decide))).trans ?_
  simp only [S14 hR, S19 hR, G50]

set_option maxRecDepth 20000 in
theorem S51 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 51 x y z ↔ G51 m A y z := by
  refine (bit_ex1 (row_eq n m s 51 (.ex 1 50) rfl rfl (by decide))).trans ?_
  simp only [S50 hR, G51, G50, G14, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S52 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 52 x y z ↔ G52 m A x y z := by
  refine (bit_and (row_eq n m s 52 (.and 45 47) rfl rfl (by decide))).trans ?_
  simp only [S45 hR, S47 hR, G52]

set_option maxRecDepth 20000 in
theorem S53 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 53 x y z ↔ G53 m A x y := by
  refine (bit_ex3 (row_eq n m s 53 (.ex 3 52) rfl rfl (by decide))).trans ?_
  simp only [S52 hR, G53]

set_option maxRecDepth 20000 in
theorem S54 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 54 x y z ↔ G54 m A x y z := by
  refine (bit_and (row_eq n m s 54 (.and 49 51) rfl rfl (by decide))).trans ?_
  simp only [S49 hR, S51 hR, G54]

set_option maxRecDepth 20000 in
theorem S55 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 55 x y z ↔ G55 m A x y z := by
  refine (bit_and (row_eq n m s 55 (.and 43 54) rfl rfl (by decide))).trans ?_
  simp only [S43 hR, S54 hR, G55]

set_option maxRecDepth 20000 in
theorem S56 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 56 x y z ↔ G56 m A x y := by
  refine (bit_ex3 (row_eq n m s 56 (.ex 3 55) rfl rfl (by decide))).trans ?_
  simp only [S55 hR, G56]

set_option maxRecDepth 20000 in
theorem S57 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 57 x y z ↔ G57 m A x y := by
  refine (bit_and (row_eq n m s 57 (.and 41 39) rfl rfl (by decide))).trans ?_
  simp only [S41 hR, S39 hR, G57]

set_option maxRecDepth 20000 in
theorem S58 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 58 x y z ↔ G58 m A x y := by
  refine (bit_and (row_eq n m s 58 (.and 57 56) rfl rfl (by decide))).trans ?_
  simp only [S57 hR, S56 hR, G58]

set_option maxRecDepth 20000 in
theorem S59 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 59 x y z ↔ G59 m A x y := by
  refine (bit_or (row_eq n m s 59 (.or 53 58) rfl rfl (by decide))).trans ?_
  simp only [S53 hR, S58 hR, G59]

set_option maxRecDepth 20000 in
theorem S60 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 60 x y z ↔ G60 m A x y := by
  refine (bit_or (row_eq n m s 60 (.or 18 59) rfl rfl (by decide))).trans ?_
  simp only [S18 hR, S59 hR, G60]

set_option maxRecDepth 20000 in
theorem S61 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 61 x y z ↔ G61 m A x y z := by
  refine (bit_and (row_eq n m s 61 (.and 45 51) rfl rfl (by decide))).trans ?_
  simp only [S45 hR, S51 hR, G61]

set_option maxRecDepth 20000 in
theorem S62 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 62 x y z ↔ G62 m A x y := by
  refine (bit_ex3 (row_eq n m s 62 (.ex 3 61) rfl rfl (by decide))).trans ?_
  simp only [S61 hR, G62]

set_option maxRecDepth 20000 in
theorem S63 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 63 x y z ↔ G63 m A x y z := by
  refine (bit_and (row_eq n m s 63 (.and 49 47) rfl rfl (by decide))).trans ?_
  simp only [S49 hR, S47 hR, G63]

set_option maxRecDepth 20000 in
theorem S64 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 64 x y z ↔ G64 m A x y := by
  refine (bit_ex3 (row_eq n m s 64 (.ex 3 63) rfl rfl (by decide))).trans ?_
  simp only [S63 hR, G64]

set_option maxRecDepth 20000 in
theorem S65 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 65 x y z ↔ G65 m A x y := by
  refine (bit_or (row_eq n m s 65 (.or 62 64) rfl rfl (by decide))).trans ?_
  simp only [S62 hR, S64 hR, G65]

set_option maxRecDepth 20000 in
theorem S66 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 66 x y z ↔ G66 m A x y := by
  refine (bit_or (row_eq n m s 66 (.or 19 65) rfl rfl (by decide))).trans ?_
  simp only [S19 hR, S65 hR, G66]

set_option maxRecDepth 20000 in
theorem S67 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 67 x y z ↔ G67 m A x y := by
  refine (bit_not (row_eq n m s 67 (.not 2) rfl rfl (by decide))).trans ?_
  simp only [S2 hR, G67]

set_option maxRecDepth 20000 in
theorem S68 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 68 x y z ↔ G68 m A x y := by
  refine (bit_and (row_eq n m s 68 (.and 60 67) rfl rfl (by decide))).trans ?_
  simp only [S60 hR, S67 hR, G68]

set_option maxRecDepth 20000 in
theorem S69 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 69 x y z ↔ G69 m A y := by
  refine (bit_ex1 (row_eq n m s 69 (.ex 1 68) rfl rfl (by decide))).trans ?_
  simp only [S68 hR, G69]

set_option maxRecDepth 20000 in
theorem S70 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 70 x y z ↔ G70 m A := by
  refine (bit_ex2 (row_eq n m s 70 (.ex 2 69) rfl rfl (by decide))).trans ?_
  simp only [S69 hR, G70]

set_option maxRecDepth 20000 in
theorem S71 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 71 x y z ↔ G71 m A x y := by
  refine (bit_not (row_eq n m s 71 (.not 3) rfl rfl (by decide))).trans ?_
  simp only [S3 hR, G71]

set_option maxRecDepth 20000 in
theorem S72 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 72 x y z ↔ G72 m A x y := by
  refine (bit_and (row_eq n m s 72 (.and 66 71) rfl rfl (by decide))).trans ?_
  simp only [S66 hR, S71 hR, G72]

set_option maxRecDepth 20000 in
theorem S73 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 73 x y z ↔ G73 m A y := by
  refine (bit_ex1 (row_eq n m s 73 (.ex 1 72) rfl rfl (by decide))).trans ?_
  simp only [S72 hR, G73]

set_option maxRecDepth 20000 in
theorem S74 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 74 x y z ↔ G74 m A := by
  refine (bit_ex2 (row_eq n m s 74 (.ex 2 73) rfl rfl (by decide))).trans ?_
  simp only [S73 hR, G74]

set_option maxRecDepth 20000 in
theorem S75 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 75 x y z ↔ G75 m A := by
  refine (bit_or (row_eq n m s 75 (.or 70 74) rfl rfl (by decide))).trans ?_
  simp only [S70 hR, S74 hR, G75]

set_option maxRecDepth 20000 in
theorem S76 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 76 x y z ↔ G76 m A := by
  refine (bit_or (row_eq n m s 76 (.or 4 75) rfl rfl (by decide))).trans ?_
  simp only [S4 hR, S75 hR, G76]

set_option maxRecDepth 20000 in
theorem S77 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 77 x y z ↔ G77 m A := by
  refine (bit_and (row_eq n m s 77 (.and 20 26) rfl rfl (by decide))).trans ?_
  simp only [S20 hR, S26 hR, G77]

set_option maxRecDepth 20000 in
theorem S78 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 78 x y z ↔ G78 m A := by
  refine (bit_not (row_eq n m s 78 (.not 76) rfl rfl (by decide))).trans ?_
  simp only [S76 hR, G78]

set_option maxRecDepth 20000 in
theorem S79 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 79 x y z ↔ G79 m A := by
  refine (bit_and (row_eq n m s 79 (.and 77 78) rfl rfl (by decide))).trans ?_
  simp only [S77 hR, S78 hR, G79]

set_option maxRecDepth 20000 in
theorem S80 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 80 x y z ↔ G80 m A := by
  refine (bit_or (row_eq n m s 80 (.or 5 79) rfl rfl (by decide))).trans ?_
  simp only [S5 hR, S79 hR, G80]

set_option maxRecDepth 20000 in
theorem S81 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 81 x y z ↔ G81 m A := by
  refine (bit_not (row_eq n m s 81 (.not 80) rfl rfl (by decide))).trans ?_
  simp only [S80 hR, G81]

set_option maxRecDepth 20000 in
theorem S82 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 82 x y z ↔ G82 m A := by
  refine (bit_and (row_eq n m s 82 (.and 81 25) rfl rfl (by decide))).trans ?_
  simp only [S81 hR, S25 hR, G82]

set_option maxRecDepth 20000 in
theorem S83 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 83 x y z ↔ G83 m A := by
  refine (bit_and (row_eq n m s 83 (.and 82 76) rfl rfl (by decide))).trans ?_
  simp only [S82 hR, S76 hR, G83]

set_option maxRecDepth 20000 in
theorem S84 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 84 x y z ↔ G84 m A x y := by
  refine (bit_and (row_eq n m s 84 (.and 13 66) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S66 hR, G84]

set_option maxRecDepth 20000 in
theorem S85 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 85 x y z ↔ G85 m A y := by
  refine (bit_ex1 (row_eq n m s 85 (.ex 1 84) rfl rfl (by decide))).trans ?_
  simp only [S84 hR, G85, G84, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S86 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 86 x y z ↔ G86 m A := by
  refine (bit_ex2 (row_eq n m s 86 (.ex 2 85) rfl rfl (by decide))).trans ?_
  simp only [S85 hR, G86]

set_option maxRecDepth 20000 in
theorem S87 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 87 x y z ↔ G87 m A := by
  refine (bit_not (row_eq n m s 87 (.not 86) rfl rfl (by decide))).trans ?_
  simp only [S86 hR, G87]

set_option maxRecDepth 20000 in
theorem S88 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 88 x y z ↔ G88 m A := by
  refine (bit_not (row_eq n m s 88 (.not 9) rfl rfl (by decide))).trans ?_
  simp only [S9 hR, G88]

set_option maxRecDepth 20000 in
theorem S89 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 89 x y z ↔ G89 m A := by
  refine (bit_and (row_eq n m s 89 (.and 87 88) rfl rfl (by decide))).trans ?_
  simp only [S87 hR, S88 hR, G89]

set_option maxRecDepth 20000 in
theorem S90 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 90 x y z ↔ G90 m A := by
  refine (bit_and (row_eq n m s 90 (.and 5 89) rfl rfl (by decide))).trans ?_
  simp only [S5 hR, S89 hR, G90]

set_option maxRecDepth 20000 in
theorem S91 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 91 x y z ↔ G91 m A x := by
  refine (bit_or (row_eq n m s 91 (.or 6 7) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, S7 hR, G91]

set_option maxRecDepth 20000 in
theorem S92 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 92 x y z ↔ G92 m A x := by
  refine (bit_or (row_eq n m s 92 (.or 6 8) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, S8 hR, G92]

set_option maxRecDepth 20000 in
theorem S93 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 93 x y z ↔ G93 m A x := by
  refine (bit_or (row_eq n m s 93 (.or 7 8) rfl rfl (by decide))).trans ?_
  simp only [S7 hR, S8 hR, G93]

set_option maxRecDepth 20000 in
theorem S94 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 94 x y z ↔ G94 m A x := by
  refine (bit_or (row_eq n m s 94 (.or 91 8) rfl rfl (by decide))).trans ?_
  simp only [S91 hR, S8 hR, G94]

set_option maxRecDepth 20000 in
theorem S95 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 95 x y z ↔ G95 m A x := by
  refine (bit_not (row_eq n m s 95 (.not 94) rfl rfl (by decide))).trans ?_
  simp only [S94 hR, G95]

set_option maxRecDepth 20000 in
theorem S96 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 96 x y z ↔ G96 m A x y := by
  refine (bit_and (row_eq n m s 96 (.and 13 6) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S6 hR, G96]

set_option maxRecDepth 20000 in
theorem S97 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 97 x y z ↔ G97 m A y := by
  refine (bit_ex1 (row_eq n m s 97 (.ex 1 96) rfl rfl (by decide))).trans ?_
  simp only [S96 hR, G97, G96, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S98 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 98 x y z ↔ G98 m A x y := by
  refine (bit_and (row_eq n m s 98 (.and 66 97) rfl rfl (by decide))).trans ?_
  simp only [S66 hR, S97 hR, G98]

set_option maxRecDepth 20000 in
theorem S99 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 99 x y z ↔ G99 m A x := by
  refine (bit_ex2 (row_eq n m s 99 (.ex 2 98) rfl rfl (by decide))).trans ?_
  simp only [S98 hR, G99]

set_option maxRecDepth 20000 in
theorem S100 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 100 x y z ↔ G100 m A x y := by
  refine (bit_and (row_eq n m s 100 (.and 13 7) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S7 hR, G100]

set_option maxRecDepth 20000 in
theorem S101 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 101 x y z ↔ G101 m A y := by
  refine (bit_ex1 (row_eq n m s 101 (.ex 1 100) rfl rfl (by decide))).trans ?_
  simp only [S100 hR, G101, G100, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S102 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 102 x y z ↔ G102 m A x y := by
  refine (bit_and (row_eq n m s 102 (.and 66 101) rfl rfl (by decide))).trans ?_
  simp only [S66 hR, S101 hR, G102]

set_option maxRecDepth 20000 in
theorem S103 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 103 x y z ↔ G103 m A x := by
  refine (bit_ex2 (row_eq n m s 103 (.ex 2 102) rfl rfl (by decide))).trans ?_
  simp only [S102 hR, G103]

set_option maxRecDepth 20000 in
theorem S104 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 104 x y z ↔ G104 m A x y := by
  refine (bit_and (row_eq n m s 104 (.and 13 8) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S8 hR, G104]

set_option maxRecDepth 20000 in
theorem S105 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 105 x y z ↔ G105 m A y := by
  refine (bit_ex1 (row_eq n m s 105 (.ex 1 104) rfl rfl (by decide))).trans ?_
  simp only [S104 hR, G105, G104, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S106 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 106 x y z ↔ G106 m A x y := by
  refine (bit_and (row_eq n m s 106 (.and 66 105) rfl rfl (by decide))).trans ?_
  simp only [S66 hR, S105 hR, G106]

set_option maxRecDepth 20000 in
theorem S107 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 107 x y z ↔ G107 m A x := by
  refine (bit_ex2 (row_eq n m s 107 (.ex 2 106) rfl rfl (by decide))).trans ?_
  simp only [S106 hR, G107]

set_option maxRecDepth 20000 in
theorem S108 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 108 x y z ↔ G108 m A x := by
  refine (bit_and (row_eq n m s 108 (.and 99 103) rfl rfl (by decide))).trans ?_
  simp only [S99 hR, S103 hR, G108]

set_option maxRecDepth 20000 in
theorem S109 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 109 x y z ↔ G109 m A x := by
  refine (bit_and (row_eq n m s 109 (.and 99 107) rfl rfl (by decide))).trans ?_
  simp only [S99 hR, S107 hR, G109]

set_option maxRecDepth 20000 in
theorem S110 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 110 x y z ↔ G110 m A x := by
  refine (bit_and (row_eq n m s 110 (.and 103 107) rfl rfl (by decide))).trans ?_
  simp only [S103 hR, S107 hR, G110]

set_option maxRecDepth 20000 in
theorem S111 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 111 x y z ↔ G111 m A x := by
  refine (bit_and (row_eq n m s 111 (.and 108 107) rfl rfl (by decide))).trans ?_
  simp only [S108 hR, S107 hR, G111]

set_option maxRecDepth 20000 in
theorem S112 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 112 x y z ↔ G112 m A x := by
  refine (bit_and (row_eq n m s 112 (.and 95 111) rfl rfl (by decide))).trans ?_
  simp only [S95 hR, S111 hR, G112]

set_option maxRecDepth 20000 in
theorem S113 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 113 x y z ↔ G113 m A x := by
  refine (bit_or (row_eq n m s 113 (.or 108 109) rfl rfl (by decide))).trans ?_
  simp only [S108 hR, S109 hR, G113]

set_option maxRecDepth 20000 in
theorem S114 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 114 x y z ↔ G114 m A x := by
  refine (bit_or (row_eq n m s 114 (.or 113 110) rfl rfl (by decide))).trans ?_
  simp only [S113 hR, S110 hR, G114]

set_option maxRecDepth 20000 in
theorem S115 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 115 x y z ↔ G115 m A x := by
  refine (bit_and (row_eq n m s 115 (.and 95 114) rfl rfl (by decide))).trans ?_
  simp only [S95 hR, S114 hR, G115]

set_option maxRecDepth 20000 in
theorem S116 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 116 x y z ↔ G116 m A x := by
  refine (bit_or (row_eq n m s 116 (.or 99 103) rfl rfl (by decide))).trans ?_
  simp only [S99 hR, S103 hR, G116]

set_option maxRecDepth 20000 in
theorem S117 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 117 x y z ↔ G117 m A x := by
  refine (bit_or (row_eq n m s 117 (.or 116 107) rfl rfl (by decide))).trans ?_
  simp only [S116 hR, S107 hR, G117]

set_option maxRecDepth 20000 in
theorem S118 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 118 x y z ↔ G118 m A x := by
  refine (bit_and (row_eq n m s 118 (.and 95 117) rfl rfl (by decide))).trans ?_
  simp only [S95 hR, S117 hR, G118]

set_option maxRecDepth 20000 in
theorem S119 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 119 x y z ↔ G119 m A := by
  refine (bit_ex1 (row_eq n m s 119 (.ex 1 112) rfl rfl (by decide))).trans ?_
  simp only [S112 hR, G119]

set_option maxRecDepth 20000 in
theorem S120 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 120 x y z ↔ G120 m A := by
  refine (bit_ex1 (row_eq n m s 120 (.ex 1 115) rfl rfl (by decide))).trans ?_
  simp only [S115 hR, G120]

set_option maxRecDepth 20000 in
theorem S121 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 121 x y z ↔ G121 m A := by
  refine (bit_ex1 (row_eq n m s 121 (.ex 1 118) rfl rfl (by decide))).trans ?_
  simp only [S118 hR, G121]

set_option maxRecDepth 20000 in
theorem S122 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 122 x y z ↔ G122 m A := by
  refine (bit_not (row_eq n m s 122 (.not 119) rfl rfl (by decide))).trans ?_
  simp only [S119 hR, G122]

set_option maxRecDepth 20000 in
theorem S123 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 123 x y z ↔ G123 m A x := by
  refine (bit_and (row_eq n m s 123 (.and 122 115) rfl rfl (by decide))).trans ?_
  simp only [S122 hR, S115 hR, G123]

set_option maxRecDepth 20000 in
theorem S124 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 124 x y z ↔ G124 m A x := by
  refine (bit_or (row_eq n m s 124 (.or 112 123) rfl rfl (by decide))).trans ?_
  simp only [S112 hR, S123 hR, G124]

set_option maxRecDepth 20000 in
theorem S125 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 125 x y z ↔ G125 m A := by
  refine (bit_not (row_eq n m s 125 (.not 120) rfl rfl (by decide))).trans ?_
  simp only [S120 hR, G125]

set_option maxRecDepth 20000 in
theorem S126 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 126 x y z ↔ G126 m A x := by
  refine (bit_and (row_eq n m s 126 (.and 125 118) rfl rfl (by decide))).trans ?_
  simp only [S125 hR, S118 hR, G126]

set_option maxRecDepth 20000 in
theorem S127 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 127 x y z ↔ G127 m A := by
  refine (bit_not (row_eq n m s 127 (.not 121) rfl rfl (by decide))).trans ?_
  simp only [S121 hR, G127]

set_option maxRecDepth 20000 in
theorem S128 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 128 x y z ↔ G128 m A x := by
  refine (bit_and (row_eq n m s 128 (.and 127 95) rfl rfl (by decide))).trans ?_
  simp only [S127 hR, S95 hR, G128]

set_option maxRecDepth 20000 in
theorem S129 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 129 x y z ↔ G129 m A x := by
  refine (bit_or (row_eq n m s 129 (.or 126 128) rfl rfl (by decide))).trans ?_
  simp only [S126 hR, S128 hR, G129]

set_option maxRecDepth 20000 in
theorem S130 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 130 x y z ↔ G130 m A x := by
  refine (bit_or (row_eq n m s 130 (.or 124 129) rfl rfl (by decide))).trans ?_
  simp only [S124 hR, S129 hR, G130]

set_option maxRecDepth 20000 in
theorem S131 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 131 x y z ↔ G131 m A x y := by
  refine (bit_and (row_eq n m s 131 (.and 13 130) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S130 hR, G131]

set_option maxRecDepth 20000 in
theorem S132 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 132 x y z ↔ G132 m A y := by
  refine (bit_ex1 (row_eq n m s 132 (.ex 1 131) rfl rfl (by decide))).trans ?_
  simp only [S131 hR, G132, G131, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S133 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 133 x y z ↔ G133 m A x y := by
  refine (bit_and (row_eq n m s 133 (.and 132 16) rfl rfl (by decide))).trans ?_
  simp only [S132 hR, S16 hR, G133]

set_option maxRecDepth 20000 in
theorem S134 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 134 x y z ↔ G134 m A x := by
  refine (bit_ex2 (row_eq n m s 134 (.ex 2 133) rfl rfl (by decide))).trans ?_
  simp only [S133 hR, G134]

set_option maxRecDepth 20000 in
theorem S135 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 135 x y z ↔ G135 m A x := by
  refine (bit_not (row_eq n m s 135 (.not 134) rfl rfl (by decide))).trans ?_
  simp only [S134 hR, G135]

set_option maxRecDepth 20000 in
theorem S136 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 136 x y z ↔ G136 m A x := by
  refine (bit_and (row_eq n m s 136 (.and 130 135) rfl rfl (by decide))).trans ?_
  simp only [S130 hR, S135 hR, G136]

set_option maxRecDepth 20000 in
theorem S137 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 137 x y z ↔ G137 m A x := by
  refine (bit_and (row_eq n m s 137 (.and 90 136) rfl rfl (by decide))).trans ?_
  simp only [S90 hR, S136 hR, G137]

set_option maxRecDepth 20000 in
theorem S138 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 138 x y z ↔ G138 m A x y := by
  refine (bit_and (row_eq n m s 138 (.and 13 137) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S137 hR, G138]

set_option maxRecDepth 20000 in
theorem S139 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 139 x y z ↔ G139 m A y := by
  refine (bit_ex1 (row_eq n m s 139 (.ex 1 138) rfl rfl (by decide))).trans ?_
  simp only [S138 hR, G139, G138, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S140 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 140 x y z ↔ G140 m A x y := by
  refine (bit_and (row_eq n m s 140 (.and 60 139) rfl rfl (by decide))).trans ?_
  simp only [S60 hR, S139 hR, G140]

set_option maxRecDepth 20000 in
theorem S141 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 141 x y z ↔ G141 m A x := by
  refine (bit_ex2 (row_eq n m s 141 (.ex 2 140) rfl rfl (by decide))).trans ?_
  simp only [S140 hR, G141]

set_option maxRecDepth 20000 in
theorem S142 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 142 x y z ↔ G142 m A x := by
  refine (bit_not (row_eq n m s 142 (.not 99) rfl rfl (by decide))).trans ?_
  simp only [S99 hR, G142]

set_option maxRecDepth 20000 in
theorem S143 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 143 x y z ↔ G143 m A x := by
  refine (bit_and (row_eq n m s 143 (.and 141 142) rfl rfl (by decide))).trans ?_
  simp only [S141 hR, S142 hR, G143]

set_option maxRecDepth 20000 in
theorem S144 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 144 x y z ↔ G144 m A x := by
  refine (bit_not (row_eq n m s 144 (.not 103) rfl rfl (by decide))).trans ?_
  simp only [S103 hR, G144]

set_option maxRecDepth 20000 in
theorem S145 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 145 x y z ↔ G145 m A x := by
  refine (bit_and (row_eq n m s 145 (.and 99 144) rfl rfl (by decide))).trans ?_
  simp only [S99 hR, S144 hR, G145]

set_option maxRecDepth 20000 in
theorem S146 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 146 x y z ↔ G146 m A x := by
  refine (bit_and (row_eq n m s 146 (.and 141 145) rfl rfl (by decide))).trans ?_
  simp only [S141 hR, S145 hR, G146]

set_option maxRecDepth 20000 in
theorem S147 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 147 x y z ↔ G147 m A x := by
  refine (bit_not (row_eq n m s 147 (.not 107) rfl rfl (by decide))).trans ?_
  simp only [S107 hR, G147]

set_option maxRecDepth 20000 in
theorem S148 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 148 x y z ↔ G148 m A x := by
  refine (bit_and (row_eq n m s 148 (.and 108 147) rfl rfl (by decide))).trans ?_
  simp only [S108 hR, S147 hR, G148]

set_option maxRecDepth 20000 in
theorem S149 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 149 x y z ↔ G149 m A x := by
  refine (bit_and (row_eq n m s 149 (.and 141 148) rfl rfl (by decide))).trans ?_
  simp only [S141 hR, S148 hR, G149]

set_option maxRecDepth 20000 in
theorem S150 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 150 x y z ↔ G150 m A x := by
  refine (bit_and (row_eq n m s 150 (.and 141 111) rfl rfl (by decide))).trans ?_
  simp only [S141 hR, S111 hR, G150]

set_option maxRecDepth 20000 in
theorem S151 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 151 x y z ↔ G151 m A := by
  refine (bit_ex1 (row_eq n m s 151 (.ex 1 150) rfl rfl (by decide))).trans ?_
  simp only [S150 hR, G151]

set_option maxRecDepth 20000 in
theorem S152 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 152 x y z ↔ G152 m A x y := by
  refine (bit_and (row_eq n m s 152 (.and 13 150) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S150 hR, G152]

set_option maxRecDepth 20000 in
theorem S153 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 153 x y z ↔ G153 m A y := by
  refine (bit_ex1 (row_eq n m s 153 (.ex 1 152) rfl rfl (by decide))).trans ?_
  simp only [S152 hR, G153, G152, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S154 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 154 x y z ↔ G154 m A x y := by
  refine (bit_and (row_eq n m s 154 (.and 66 153) rfl rfl (by decide))).trans ?_
  simp only [S66 hR, S153 hR, G154]

set_option maxRecDepth 20000 in
theorem S155 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 155 x y z ↔ G155 m A x := by
  refine (bit_ex2 (row_eq n m s 155 (.ex 2 154) rfl rfl (by decide))).trans ?_
  simp only [S154 hR, G155]

set_option maxRecDepth 20000 in
theorem S156 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 156 x y z ↔ G156 m A x := by
  refine (bit_and (row_eq n m s 156 (.and 155 6) rfl rfl (by decide))).trans ?_
  simp only [S155 hR, S6 hR, G156]

set_option maxRecDepth 20000 in
theorem S157 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 157 x y z ↔ G157 m A x := by
  refine (bit_and (row_eq n m s 157 (.and 155 7) rfl rfl (by decide))).trans ?_
  simp only [S155 hR, S7 hR, G157]

set_option maxRecDepth 20000 in
theorem S158 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 158 x y z ↔ G158 m A x := by
  refine (bit_and (row_eq n m s 158 (.and 155 8) rfl rfl (by decide))).trans ?_
  simp only [S155 hR, S8 hR, G158]

set_option maxRecDepth 20000 in
theorem S159 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 159 x y z ↔ G159 m A x := by
  refine (bit_or (row_eq n m s 159 (.or 10 156) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, S156 hR, G159]

set_option maxRecDepth 20000 in
theorem S160 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 160 x y z ↔ G160 m A x y := by
  refine (bit_and (row_eq n m s 160 (.and 13 10) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S10 hR, G160]

set_option maxRecDepth 20000 in
theorem S161 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 161 x y z ↔ G161 m A y := by
  refine (bit_ex1 (row_eq n m s 161 (.ex 1 160) rfl rfl (by decide))).trans ?_
  simp only [S160 hR, G161, G160, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S162 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 162 x y z ↔ G162 m A x y := by
  refine (bit_and (row_eq n m s 162 (.and 66 161) rfl rfl (by decide))).trans ?_
  simp only [S66 hR, S161 hR, G162]

set_option maxRecDepth 20000 in
theorem S163 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 163 x y z ↔ G163 m A x := by
  refine (bit_ex2 (row_eq n m s 163 (.ex 2 162) rfl rfl (by decide))).trans ?_
  simp only [S162 hR, G163]

set_option maxRecDepth 20000 in
theorem S164 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 164 x y z ↔ G164 m A x := by
  refine (bit_and (row_eq n m s 164 (.and 91 163) rfl rfl (by decide))).trans ?_
  simp only [S91 hR, S163 hR, G164]

set_option maxRecDepth 20000 in
theorem S165 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 165 x y z ↔ G165 m A x := by
  refine (bit_or (row_eq n m s 165 (.or 159 164) rfl rfl (by decide))).trans ?_
  simp only [S159 hR, S164 hR, G165]

set_option maxRecDepth 20000 in
theorem S166 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 166 x y z ↔ G166 m A x := by
  refine (bit_not (row_eq n m s 166 (.not 10) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, G166]

set_option maxRecDepth 20000 in
theorem S167 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 167 x y z ↔ G167 m A x := by
  refine (bit_and (row_eq n m s 167 (.and 165 166) rfl rfl (by decide))).trans ?_
  simp only [S165 hR, S166 hR, G167]

set_option maxRecDepth 20000 in
theorem S168 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 168 x y z ↔ G168 m A := by
  refine (bit_ex1 (row_eq n m s 168 (.ex 1 167) rfl rfl (by decide))).trans ?_
  simp only [S167 hR, G168]

set_option maxRecDepth 20000 in
theorem S169 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 169 x y z ↔ G169 m A x := by
  refine (bit_or (row_eq n m s 169 (.or 11 156) rfl rfl (by decide))).trans ?_
  simp only [S11 hR, S156 hR, G169]

set_option maxRecDepth 20000 in
theorem S170 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 170 x y z ↔ G170 m A x y := by
  refine (bit_and (row_eq n m s 170 (.and 13 11) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S11 hR, G170]

set_option maxRecDepth 20000 in
theorem S171 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 171 x y z ↔ G171 m A y := by
  refine (bit_ex1 (row_eq n m s 171 (.ex 1 170) rfl rfl (by decide))).trans ?_
  simp only [S170 hR, G171, G170, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S172 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 172 x y z ↔ G172 m A x y := by
  refine (bit_and (row_eq n m s 172 (.and 66 171) rfl rfl (by decide))).trans ?_
  simp only [S66 hR, S171 hR, G172]

set_option maxRecDepth 20000 in
theorem S173 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 173 x y z ↔ G173 m A x := by
  refine (bit_ex2 (row_eq n m s 173 (.ex 2 172) rfl rfl (by decide))).trans ?_
  simp only [S172 hR, G173]

set_option maxRecDepth 20000 in
theorem S174 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 174 x y z ↔ G174 m A x := by
  refine (bit_and (row_eq n m s 174 (.and 92 173) rfl rfl (by decide))).trans ?_
  simp only [S92 hR, S173 hR, G174]

set_option maxRecDepth 20000 in
theorem S175 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 175 x y z ↔ G175 m A x := by
  refine (bit_or (row_eq n m s 175 (.or 169 174) rfl rfl (by decide))).trans ?_
  simp only [S169 hR, S174 hR, G175]

set_option maxRecDepth 20000 in
theorem S176 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 176 x y z ↔ G176 m A x := by
  refine (bit_not (row_eq n m s 176 (.not 11) rfl rfl (by decide))).trans ?_
  simp only [S11 hR, G176]

set_option maxRecDepth 20000 in
theorem S177 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 177 x y z ↔ G177 m A x := by
  refine (bit_and (row_eq n m s 177 (.and 175 176) rfl rfl (by decide))).trans ?_
  simp only [S175 hR, S176 hR, G177]

set_option maxRecDepth 20000 in
theorem S178 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 178 x y z ↔ G178 m A := by
  refine (bit_ex1 (row_eq n m s 178 (.ex 1 177) rfl rfl (by decide))).trans ?_
  simp only [S177 hR, G178]

set_option maxRecDepth 20000 in
theorem S179 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 179 x y z ↔ G179 m A x := by
  refine (bit_or (row_eq n m s 179 (.or 12 157) rfl rfl (by decide))).trans ?_
  simp only [S12 hR, S157 hR, G179]

set_option maxRecDepth 20000 in
theorem S180 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 180 x y z ↔ G180 m A x y := by
  refine (bit_and (row_eq n m s 180 (.and 13 12) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S12 hR, G180]

set_option maxRecDepth 20000 in
theorem S181 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 181 x y z ↔ G181 m A y := by
  refine (bit_ex1 (row_eq n m s 181 (.ex 1 180) rfl rfl (by decide))).trans ?_
  simp only [S180 hR, G181, G180, G13, exists_eq_left, exists_eq_left']

set_option maxRecDepth 20000 in
theorem S182 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 182 x y z ↔ G182 m A x y := by
  refine (bit_and (row_eq n m s 182 (.and 66 181) rfl rfl (by decide))).trans ?_
  simp only [S66 hR, S181 hR, G182]

set_option maxRecDepth 20000 in
theorem S183 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 183 x y z ↔ G183 m A x := by
  refine (bit_ex2 (row_eq n m s 183 (.ex 2 182) rfl rfl (by decide))).trans ?_
  simp only [S182 hR, G183]

set_option maxRecDepth 20000 in
theorem S184 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 184 x y z ↔ G184 m A x := by
  refine (bit_and (row_eq n m s 184 (.and 93 183) rfl rfl (by decide))).trans ?_
  simp only [S93 hR, S183 hR, G184]

set_option maxRecDepth 20000 in
theorem S185 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 185 x y z ↔ G185 m A x := by
  refine (bit_or (row_eq n m s 185 (.or 179 184) rfl rfl (by decide))).trans ?_
  simp only [S179 hR, S184 hR, G185]

set_option maxRecDepth 20000 in
theorem S186 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 186 x y z ↔ G186 m A x := by
  refine (bit_not (row_eq n m s 186 (.not 12) rfl rfl (by decide))).trans ?_
  simp only [S12 hR, G186]

set_option maxRecDepth 20000 in
theorem S187 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 187 x y z ↔ G187 m A x := by
  refine (bit_and (row_eq n m s 187 (.and 185 186) rfl rfl (by decide))).trans ?_
  simp only [S185 hR, S186 hR, G187]

set_option maxRecDepth 20000 in
theorem S188 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 188 x y z ↔ G188 m A := by
  refine (bit_ex1 (row_eq n m s 188 (.ex 1 187) rfl rfl (by decide))).trans ?_
  simp only [S187 hR, G188]

set_option maxRecDepth 20000 in
theorem S189 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 189 x y z ↔ G189 m A := by
  refine (bit_or (row_eq n m s 189 (.or 168 178) rfl rfl (by decide))).trans ?_
  simp only [S168 hR, S178 hR, G189]

set_option maxRecDepth 20000 in
theorem S190 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 190 x y z ↔ G190 m A := by
  refine (bit_or (row_eq n m s 190 (.or 189 188) rfl rfl (by decide))).trans ?_
  simp only [S189 hR, S188 hR, G190]

set_option maxRecDepth 20000 in
theorem S191 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 191 x y z ↔ G191 m A := by
  refine (bit_not (row_eq n m s 191 (.not 190) rfl rfl (by decide))).trans ?_
  simp only [S190 hR, G191]

set_option maxRecDepth 20000 in
theorem S192 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 192 x y z ↔ G192 m A := by
  refine (bit_and (row_eq n m s 192 (.and 151 191) rfl rfl (by decide))).trans ?_
  simp only [S151 hR, S191 hR, G192]

set_option maxRecDepth 20000 in
theorem S193 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 193 x y z ↔ G193 m A x := by
  refine (bit_and (row_eq n m s 193 (.and 10 157) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, S157 hR, G193]

set_option maxRecDepth 20000 in
theorem S194 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 194 x y z ↔ G194 m A := by
  refine (bit_ex1 (row_eq n m s 194 (.ex 1 193) rfl rfl (by decide))).trans ?_
  simp only [S193 hR, G194]

set_option maxRecDepth 20000 in
theorem S195 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 195 x y z ↔ G195 m A := by
  refine (bit_not (row_eq n m s 195 (.not 194) rfl rfl (by decide))).trans ?_
  simp only [S194 hR, G195]

set_option maxRecDepth 20000 in
theorem S196 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 196 x y z ↔ G196 m A := by
  refine (bit_and (row_eq n m s 196 (.and 192 195) rfl rfl (by decide))).trans ?_
  simp only [S192 hR, S195 hR, G196]

set_option maxRecDepth 20000 in
theorem S197 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 197 x y z ↔ G197 m A := by
  refine (bit_not (row_eq n m s 197 (.not 196) rfl rfl (by decide))).trans ?_
  simp only [S196 hR, G197]

set_option maxRecDepth 20000 in
theorem S198 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 198 x y z ↔ G198 m A := by
  refine (bit_and (row_eq n m s 198 (.and 192 197) rfl rfl (by decide))).trans ?_
  simp only [S192 hR, S197 hR, G198]

set_option maxRecDepth 20000 in
theorem S199 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 199 x y z ↔ G199 m A x := by
  refine (bit_and (row_eq n m s 199 (.and 11 158) rfl rfl (by decide))).trans ?_
  simp only [S11 hR, S158 hR, G199]

set_option maxRecDepth 20000 in
theorem S200 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 200 x y z ↔ G200 m A := by
  refine (bit_ex1 (row_eq n m s 200 (.ex 1 199) rfl rfl (by decide))).trans ?_
  simp only [S199 hR, G200]

set_option maxRecDepth 20000 in
theorem S201 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 201 x y z ↔ G201 m A := by
  refine (bit_not (row_eq n m s 201 (.not 200) rfl rfl (by decide))).trans ?_
  simp only [S200 hR, G201]

set_option maxRecDepth 20000 in
theorem S202 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 202 x y z ↔ G202 m A := by
  refine (bit_and (row_eq n m s 202 (.and 198 201) rfl rfl (by decide))).trans ?_
  simp only [S198 hR, S201 hR, G202]

set_option maxRecDepth 20000 in
theorem S203 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 203 x y z ↔ G203 m A := by
  refine (bit_not (row_eq n m s 203 (.not 202) rfl rfl (by decide))).trans ?_
  simp only [S202 hR, G203]

set_option maxRecDepth 20000 in
theorem S204 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 204 x y z ↔ G204 m A := by
  refine (bit_and (row_eq n m s 204 (.and 197 203) rfl rfl (by decide))).trans ?_
  simp only [S197 hR, S203 hR, G204]

set_option maxRecDepth 20000 in
theorem S205 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 205 x y z ↔ G205 m A := by
  refine (bit_and (row_eq n m s 205 (.and 192 204) rfl rfl (by decide))).trans ?_
  simp only [S192 hR, S204 hR, G205]

set_option maxRecDepth 20000 in
theorem S206 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 206 x y z ↔ G206 m A x := by
  refine (bit_and (row_eq n m s 206 (.and 12 158) rfl rfl (by decide))).trans ?_
  simp only [S12 hR, S158 hR, G206]

set_option maxRecDepth 20000 in
theorem S207 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 207 x y z ↔ G207 m A := by
  refine (bit_ex1 (row_eq n m s 207 (.ex 1 206) rfl rfl (by decide))).trans ?_
  simp only [S206 hR, G207]

set_option maxRecDepth 20000 in
theorem S208 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 208 x y z ↔ G208 m A := by
  refine (bit_not (row_eq n m s 208 (.not 207) rfl rfl (by decide))).trans ?_
  simp only [S207 hR, G208]

set_option maxRecDepth 20000 in
theorem S209 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 209 x y z ↔ G209 m A := by
  refine (bit_and (row_eq n m s 209 (.and 205 208) rfl rfl (by decide))).trans ?_
  simp only [S205 hR, S208 hR, G209]

set_option maxRecDepth 20000 in
theorem S210 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 210 x y z ↔ G210 m A := by
  refine (bit_not (row_eq n m s 210 (.not 209) rfl rfl (by decide))).trans ?_
  simp only [S209 hR, G210]

set_option maxRecDepth 20000 in
theorem S211 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 211 x y z ↔ G211 m A := by
  refine (bit_and (row_eq n m s 211 (.and 204 210) rfl rfl (by decide))).trans ?_
  simp only [S204 hR, S210 hR, G211]

set_option maxRecDepth 20000 in
theorem S212 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 212 x y z ↔ G212 m A := by
  refine (bit_and (row_eq n m s 212 (.and 192 211) rfl rfl (by decide))).trans ?_
  simp only [S192 hR, S211 hR, G212]

set_option maxRecDepth 20000 in
theorem S213 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 213 x y z ↔ G213 m A x := by
  refine (bit_and (row_eq n m s 213 (.and 196 10) rfl rfl (by decide))).trans ?_
  simp only [S196 hR, S10 hR, G213]

set_option maxRecDepth 20000 in
theorem S214 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 214 x y z ↔ G214 m A x := by
  refine (bit_and (row_eq n m s 214 (.and 202 11) rfl rfl (by decide))).trans ?_
  simp only [S202 hR, S11 hR, G214]

set_option maxRecDepth 20000 in
theorem S215 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 215 x y z ↔ G215 m A x := by
  refine (bit_and (row_eq n m s 215 (.and 209 12) rfl rfl (by decide))).trans ?_
  simp only [S209 hR, S12 hR, G215]

set_option maxRecDepth 20000 in
theorem S216 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 216 x y z ↔ G216 m A x := by
  refine (bit_or (row_eq n m s 216 (.or 213 214) rfl rfl (by decide))).trans ?_
  simp only [S213 hR, S214 hR, G216]

set_option maxRecDepth 20000 in
theorem S217 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 217 x y z ↔ G217 m A x := by
  refine (bit_not (row_eq n m s 217 (.not 216) rfl rfl (by decide))).trans ?_
  simp only [S216 hR, G217]

set_option maxRecDepth 20000 in
theorem S218 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 218 x y z ↔ G218 m A x := by
  refine (bit_and (row_eq n m s 218 (.and 6 217) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, S217 hR, G218]

set_option maxRecDepth 20000 in
theorem S219 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 219 x y z ↔ G219 m A x := by
  refine (bit_and (row_eq n m s 219 (.and 7 213) rfl rfl (by decide))).trans ?_
  simp only [S7 hR, S213 hR, G219]

set_option maxRecDepth 20000 in
theorem S220 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 220 x y z ↔ G220 m A x := by
  refine (bit_or (row_eq n m s 220 (.or 218 219) rfl rfl (by decide))).trans ?_
  simp only [S218 hR, S219 hR, G220]

set_option maxRecDepth 20000 in
theorem S221 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 221 x y z ↔ G221 m A x := by
  refine (bit_and (row_eq n m s 221 (.and 8 214) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S214 hR, G221]

set_option maxRecDepth 20000 in
theorem S222 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 222 x y z ↔ G222 m A x := by
  refine (bit_or (row_eq n m s 222 (.or 220 221) rfl rfl (by decide))).trans ?_
  simp only [S220 hR, S221 hR, G222]

set_option maxRecDepth 20000 in
theorem S223 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 223 x y z ↔ G223 m A := by
  refine (bit_or (row_eq n m s 223 (.or 196 202) rfl rfl (by decide))).trans ?_
  simp only [S196 hR, S202 hR, G223]

set_option maxRecDepth 20000 in
theorem S224 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 224 x y z ↔ G224 m A x := by
  refine (bit_and (row_eq n m s 224 (.and 223 150) rfl rfl (by decide))).trans ?_
  simp only [S223 hR, S150 hR, G224]

set_option maxRecDepth 20000 in
theorem S225 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 225 x y z ↔ G225 m A x := by
  refine (bit_or (row_eq n m s 225 (.or 143 224) rfl rfl (by decide))).trans ?_
  simp only [S143 hR, S224 hR, G225]

set_option maxRecDepth 20000 in
theorem S226 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 226 x y z ↔ G226 m A x := by
  refine (bit_or (row_eq n m s 226 (.or 222 225) rfl rfl (by decide))).trans ?_
  simp only [S222 hR, S225 hR, G226]

set_option maxRecDepth 20000 in
theorem S227 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 227 x y z ↔ G227 m A x := by
  refine (bit_or (row_eq n m s 227 (.or 213 215) rfl rfl (by decide))).trans ?_
  simp only [S213 hR, S215 hR, G227]

set_option maxRecDepth 20000 in
theorem S228 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 228 x y z ↔ G228 m A x := by
  refine (bit_not (row_eq n m s 228 (.not 227) rfl rfl (by decide))).trans ?_
  simp only [S227 hR, G228]

set_option maxRecDepth 20000 in
theorem S229 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 229 x y z ↔ G229 m A x := by
  refine (bit_and (row_eq n m s 229 (.and 7 228) rfl rfl (by decide))).trans ?_
  simp only [S7 hR, S228 hR, G229]

set_option maxRecDepth 20000 in
theorem S230 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 230 x y z ↔ G230 m A x := by
  refine (bit_and (row_eq n m s 230 (.and 6 213) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, S213 hR, G230]

set_option maxRecDepth 20000 in
theorem S231 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 231 x y z ↔ G231 m A x := by
  refine (bit_or (row_eq n m s 231 (.or 229 230) rfl rfl (by decide))).trans ?_
  simp only [S229 hR, S230 hR, G231]

set_option maxRecDepth 20000 in
theorem S232 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 232 x y z ↔ G232 m A x := by
  refine (bit_and (row_eq n m s 232 (.and 8 215) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S215 hR, G232]

set_option maxRecDepth 20000 in
theorem S233 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 233 x y z ↔ G233 m A x := by
  refine (bit_or (row_eq n m s 233 (.or 231 232) rfl rfl (by decide))).trans ?_
  simp only [S231 hR, S232 hR, G233]

set_option maxRecDepth 20000 in
theorem S234 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 234 x y z ↔ G234 m A x := by
  refine (bit_and (row_eq n m s 234 (.and 209 150) rfl rfl (by decide))).trans ?_
  simp only [S209 hR, S150 hR, G234]

set_option maxRecDepth 20000 in
theorem S235 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 235 x y z ↔ G235 m A x := by
  refine (bit_or (row_eq n m s 235 (.or 146 234) rfl rfl (by decide))).trans ?_
  simp only [S146 hR, S234 hR, G235]

set_option maxRecDepth 20000 in
theorem S236 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 236 x y z ↔ G236 m A x := by
  refine (bit_or (row_eq n m s 236 (.or 233 235) rfl rfl (by decide))).trans ?_
  simp only [S233 hR, S235 hR, G236]

set_option maxRecDepth 20000 in
theorem S237 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 237 x y z ↔ G237 m A x := by
  refine (bit_or (row_eq n m s 237 (.or 214 215) rfl rfl (by decide))).trans ?_
  simp only [S214 hR, S215 hR, G237]

set_option maxRecDepth 20000 in
theorem S238 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 238 x y z ↔ G238 m A x := by
  refine (bit_not (row_eq n m s 238 (.not 237) rfl rfl (by decide))).trans ?_
  simp only [S237 hR, G238]

set_option maxRecDepth 20000 in
theorem S239 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 239 x y z ↔ G239 m A x := by
  refine (bit_and (row_eq n m s 239 (.and 8 238) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S238 hR, G239]

set_option maxRecDepth 20000 in
theorem S240 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 240 x y z ↔ G240 m A x := by
  refine (bit_and (row_eq n m s 240 (.and 6 214) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, S214 hR, G240]

set_option maxRecDepth 20000 in
theorem S241 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 241 x y z ↔ G241 m A x := by
  refine (bit_or (row_eq n m s 241 (.or 239 240) rfl rfl (by decide))).trans ?_
  simp only [S239 hR, S240 hR, G241]

set_option maxRecDepth 20000 in
theorem S242 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 242 x y z ↔ G242 m A x := by
  refine (bit_and (row_eq n m s 242 (.and 7 215) rfl rfl (by decide))).trans ?_
  simp only [S7 hR, S215 hR, G242]

set_option maxRecDepth 20000 in
theorem S243 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 243 x y z ↔ G243 m A x := by
  refine (bit_or (row_eq n m s 243 (.or 241 242) rfl rfl (by decide))).trans ?_
  simp only [S241 hR, S242 hR, G243]

set_option maxRecDepth 20000 in
theorem S244 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 244 x y z ↔ G244 m A x := by
  refine (bit_or (row_eq n m s 244 (.or 243 149) rfl rfl (by decide))).trans ?_
  simp only [S243 hR, S149 hR, G244]

set_option maxRecDepth 20000 in
theorem S245 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 245 x y z ↔ G245 m A := by
  refine (bit_or (row_eq n m s 245 (.or 212 86) rfl rfl (by decide))).trans ?_
  simp only [S212 hR, S86 hR, G245]

set_option maxRecDepth 20000 in
theorem S246 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 246 x y z ↔ G246 m A := by
  refine (bit_or (row_eq n m s 246 (.or 9 245) rfl rfl (by decide))).trans ?_
  simp only [S9 hR, S245 hR, G246]

set_option maxRecDepth 20000 in
theorem S247 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 247 x y z ↔ G247 m A := by
  refine (bit_and (row_eq n m s 247 (.and 151 190) rfl rfl (by decide))).trans ?_
  simp only [S151 hR, S190 hR, G247]

set_option maxRecDepth 20000 in
theorem S248 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 248 x y z ↔ G248 m A x := by
  refine (bit_and (row_eq n m s 248 (.and 247 165) rfl rfl (by decide))).trans ?_
  simp only [S247 hR, S165 hR, G248]

set_option maxRecDepth 20000 in
theorem S249 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 249 x y z ↔ G249 m A x := by
  refine (bit_and (row_eq n m s 249 (.and 247 175) rfl rfl (by decide))).trans ?_
  simp only [S247 hR, S175 hR, G249]

set_option maxRecDepth 20000 in
theorem S250 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 250 x y z ↔ G250 m A x := by
  refine (bit_and (row_eq n m s 250 (.and 247 185) rfl rfl (by decide))).trans ?_
  simp only [S247 hR, S185 hR, G250]

set_option maxRecDepth 20000 in
theorem S251 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 251 x y z ↔ G251 m A := by
  refine (bit_not (row_eq n m s 251 (.not 246) rfl rfl (by decide))).trans ?_
  simp only [S246 hR, G251]

set_option maxRecDepth 20000 in
theorem S252 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 252 x y z ↔ G252 m A x := by
  refine (bit_or (row_eq n m s 252 (.or 226 236) rfl rfl (by decide))).trans ?_
  simp only [S226 hR, S236 hR, G252]

set_option maxRecDepth 20000 in
theorem S253 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 253 x y z ↔ G253 m A x := by
  refine (bit_or (row_eq n m s 253 (.or 252 244) rfl rfl (by decide))).trans ?_
  simp only [S252 hR, S244 hR, G253]

set_option maxRecDepth 20000 in
theorem S254 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 254 x y z ↔ G254 m A x := by
  refine (bit_and (row_eq n m s 254 (.and 251 253) rfl rfl (by decide))).trans ?_
  simp only [S251 hR, S253 hR, G254]

end

section
variable {n : ℕ} {m : ℕ} {A : Ab n} {x y : Fin n}

theorem c18 : G18 m A x y ↔ A.e60 x y ∨ x = y := Iff.rfl
theorem c19 : G19 m A x y ↔ A.e66 x y ∨ adj m x y = true := Iff.rfl
theorem c53 : G53 m A x y ↔ ∃ v, G18 m A x v ∧ G18 m A v y := Iff.rfl
theorem c60 : G60 m A x y ↔ G18 m A x y ∨ (G53 m A x y ∨ ((G39 m A x ∧ G39 m A y) ∧
    ∃ w, G39 m A w ∧ (G19 m A x w ∧ G19 m A w y))) := Iff.rfl
theorem c66 : G66 m A x y ↔ G19 m A x y ∨ ((∃ v, G18 m A x v ∧ G19 m A v y) ∨
    (∃ v, G19 m A x v ∧ G18 m A v y)) := Iff.rfl
theorem c70 : G70 m A ↔ ∃ y x, G60 m A x y ∧ ¬ A.e60 x y := Iff.rfl
theorem c74 : G74 m A ↔ ∃ y x, G66 m A x y ∧ ¬ A.e66 x y := Iff.rfl
theorem c86 : G86 m A ↔ ∃ v, G66 m A v v := Iff.rfl
theorem c90 : G90 m A ↔ A.f80 ∧ (¬ G86 m A ∧ ¬ A.f246) := Iff.rfl
theorem c137 : G137 m A x ↔ G90 m A ∧ (G130 m A x ∧ ¬ ∃ v, G130 m A v ∧ v < x) := Iff.rfl
theorem c141 : G141 m A x ↔ ∃ v, G60 m A x v ∧ G137 m A v := Iff.rfl
theorem c99 : G99 m A x ↔ ∃ v, G66 m A x v ∧ A.c1 v := Iff.rfl
theorem c103 : G103 m A x ↔ ∃ v, G66 m A x v ∧ A.c2 v := Iff.rfl
theorem c107 : G107 m A x ↔ ∃ v, G66 m A x v ∧ A.c3 v := Iff.rfl
theorem c111 : G111 m A x ↔ (G99 m A x ∧ G103 m A x) ∧ G107 m A x := Iff.rfl
theorem c143 : G143 m A x ↔ G141 m A x ∧ ¬ G99 m A x := Iff.rfl
theorem c146 : G146 m A x ↔ G141 m A x ∧ (G99 m A x ∧ ¬ G103 m A x) := Iff.rfl
theorem c149 : G149 m A x ↔ G141 m A x ∧ ((G99 m A x ∧ G103 m A x) ∧ ¬ G107 m A x) := Iff.rfl
theorem c150 : G150 m A x ↔ G141 m A x ∧ G111 m A x := Iff.rfl
theorem c151 : G151 m A ↔ ∃ v, G150 m A v := Iff.rfl
theorem c155 : G155 m A x ↔ ∃ v, G66 m A x v ∧ G150 m A v := Iff.rfl
theorem c165 : G165 m A x ↔ (A.k1 x ∨ (G155 m A x ∧ A.c1 x)) ∨
    ((A.c1 x ∨ A.c2 x) ∧ ∃ v, G66 m A x v ∧ A.k1 v) := Iff.rfl
theorem c175 : G175 m A x ↔ (A.k2 x ∨ (G155 m A x ∧ A.c1 x)) ∨
    ((A.c1 x ∨ A.c3 x) ∧ ∃ v, G66 m A x v ∧ A.k2 v) := Iff.rfl
theorem c185 : G185 m A x ↔ (A.k3 x ∨ (G155 m A x ∧ A.c2 x)) ∨
    ((A.c2 x ∨ A.c3 x) ∧ ∃ v, G66 m A x v ∧ A.k3 v) := Iff.rfl
theorem c190 : G190 m A ↔ ((∃ v, G165 m A v ∧ ¬ A.k1 v) ∨ (∃ v, G175 m A v ∧ ¬ A.k2 v)) ∨
    (∃ v, G185 m A v ∧ ¬ A.k3 v) := Iff.rfl
theorem c192 : G192 m A ↔ G151 m A ∧ ¬ G190 m A := Iff.rfl
theorem c196 : G196 m A ↔ G192 m A ∧ ¬ ∃ v, A.k1 v ∧ (G155 m A v ∧ A.c2 v) := Iff.rfl
theorem c202 : G202 m A ↔ (G192 m A ∧ ¬ G196 m A) ∧ ¬ ∃ v, A.k2 v ∧ (G155 m A v ∧ A.c3 v) :=
  Iff.rfl
theorem c209 : G209 m A ↔ (G192 m A ∧ (¬ G196 m A ∧ ¬ G202 m A)) ∧
    ¬ ∃ v, A.k3 v ∧ (G155 m A v ∧ A.c3 v) := Iff.rfl
theorem c226 : G226 m A x ↔ (((A.c1 x ∧ ¬((G196 m A ∧ A.k1 x) ∨ (G202 m A ∧ A.k2 x))) ∨
    (A.c2 x ∧ (G196 m A ∧ A.k1 x))) ∨ (A.c3 x ∧ (G202 m A ∧ A.k2 x))) ∨
    (G143 m A x ∨ ((G196 m A ∨ G202 m A) ∧ G150 m A x)) := Iff.rfl
theorem c236 : G236 m A x ↔ (((A.c2 x ∧ ¬((G196 m A ∧ A.k1 x) ∨ (G209 m A ∧ A.k3 x))) ∨
    (A.c1 x ∧ (G196 m A ∧ A.k1 x))) ∨ (A.c3 x ∧ (G209 m A ∧ A.k3 x))) ∨
    (G146 m A x ∨ (G209 m A ∧ G150 m A x)) := Iff.rfl
theorem c244 : G244 m A x ↔ (((A.c3 x ∧ ¬((G202 m A ∧ A.k2 x) ∨ (G209 m A ∧ A.k3 x))) ∨
    (A.c1 x ∧ (G202 m A ∧ A.k2 x))) ∨ (A.c2 x ∧ (G209 m A ∧ A.k3 x))) ∨ G149 m A x := Iff.rfl
theorem c37 : G37 m A x ↔ (A.f80 ∧ A.piv x) ∨ (¬ A.f80 ∧ G33 m A x) := Iff.rfl
theorem c25 : G25 m A ↔ ∃ v w, A.piv w ∧ w < v := Iff.rfl
theorem c33 : G33 m A x ↔ ((∃ w, A.piv w ∧ w < x) ∨ ¬ G25 m A) ∧
    ¬ ∃ v, ((∃ w, A.piv w ∧ w < v) ∨ ¬ G25 m A) ∧ v < x := Iff.rfl
theorem c76 : G76 m A ↔ A.f83 ∨ (G70 m A ∨ G74 m A) := Iff.rfl
theorem c80 : G80 m A ↔ A.f80 ∨ (((∃ v, A.piv v) ∧ ¬ G25 m A) ∧ ¬ G76 m A) := Iff.rfl
theorem c83 : G83 m A ↔ (¬ G80 m A ∧ G25 m A) ∧ G76 m A := Iff.rfl
theorem c254 : G254 m A x ↔ ¬ G246 m A ∧ ((G226 m A x ∨ G236 m A x) ∨ G244 m A x) := Iff.rfl

end

theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  have h1 : (u != v) = (v != u) := by
    by_cases h : u = v
    · subst h; rfl
    · exact Bool.eq_iff_iff.mpr (by simp [bne_iff_ne, ne_comm])
  simp only [adj, pairIdx, h1, min_comm u v, max_comm u v]

section
variable {n : ℕ}

def next (m : ℕ) (A : Ab n) : Ab n :=
  ⟨G37 m A, G60 m A, G66 m A, G80 m A, G83 m A, G246 m A, G226 m A, G236 m A, G244 m A,
   G248 m A, G249 m A, G250 m A⟩

theorem rep_next {m : ℕ} {s : List ℕ} {A : Ab n} (hR : Rep s A) :
    Rep (UniformTemplate.round n 3 m template s) (next m A) :=
  ⟨fun _ _ _ => S37 hR, fun _ _ _ => S60 hR, fun _ _ _ => S66 hR, fun _ _ _ => S80 hR,
   fun _ _ _ => S83 hR, fun _ _ _ => S246 hR, fun _ _ _ => S226 hR, fun _ _ _ => S236 hR,
   fun _ _ _ => S244 hR, fun _ _ _ => S248 hR, fun _ _ _ => S249 hR, fun _ _ _ => S250 hR⟩

def Indep (m : ℕ) (P : Fin n → Prop) : Prop :=
  ∀ u v : Fin n, adj m u v = true → P u → P v → False

def NC (m : ℕ) (Q : Fin n → Prop) (A : Ab n) : Prop :=
  (∀ x y, (G18 m A x y ∨ (G53 m A x y ∨ (((∃ v, Q v ∧ G19 m A v x) ∧ (∃ v, Q v ∧ G19 m A v y)) ∧
      ∃ w, (∃ v, Q v ∧ G19 m A v w) ∧ (G19 m A x w ∧ G19 m A w y)))) → A.e60 x y) ∧
  (∀ x y, G66 m A x y → A.e66 x y)

def PivOK (A : Ab n) : Prop := (∀ x, ¬ A.piv x) ∨ ∃ p, ∀ x, A.piv x ↔ x = p

structure Inv (m : ℕ) (A : Ab n) : Prop where
  s60 : ∀ x y, A.e60 x y → A.e60 y x
  s66 : ∀ x y, A.e66 x y → A.e66 y x
  p1 : Indep m A.c1
  p2 : Indep m A.c2
  p3 : Indep m A.c3
  piv : PivOK A
  sweep : ¬ A.f80 → ¬ A.f83 → ∀ p, A.piv p → ∀ q : Fin n, 0 < q.val → q ≤ p → NC m (· = q) A
  frozen : A.f80 → NC m (G33 m A) A

variable {m : ℕ} {A : Ab n}

theorem indep_mono {P Q : Fin n → Prop} (h : Indep m P) (hQ : ∀ x, Q x → P x) : Indep m Q :=
  fun u v huv hu hv => h u v huv (hQ u hu) (hQ v hv)

theorem adj_swap {u v : Fin n} (h : adj m u v = true) : adj m v u = true := by
  rwa [adj_symm]

theorem indep_add {P X : Fin n → Prop} (hP : Indep m P) (hX : Indep m X)
    (hPX : ∀ u v : Fin n, adj m u v = true → X u → P v → False) : Indep m (fun x => P x ∨ X x) := by
  intro u v h hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hP u v h hu hv
  · exact hPX v u (adj_swap h) hv hu
  · exact hPX u v h hu hv
  · exact hX u v h hu hv

theorem indep_swap {P Q S W : Fin n → Prop} (hP : Indep m P) (hQ : Indep m Q) (hW : Indep m W)
    (hcl : ∀ u v : Fin n, adj m u v = true → S u → (P v ∨ Q v) → S v)
    (hWP : ∀ u v : Fin n, adj m u v = true → W u → P v → S v)
    (hWQ : ∀ u v : Fin n, adj m u v = true → W u → Q v → ¬ S v) :
    Indep m (fun x => ((P x ∧ ¬ S x) ∨ (Q x ∧ S x)) ∨ W x) ∧
    Indep m (fun x => (Q x ∧ ¬ S x) ∨ (P x ∧ S x)) := by
  constructor
  · intro u v h hu hv
    have h' := adj_swap h
    rcases hu with (⟨pu, su⟩ | ⟨qu, su⟩) | wu <;> rcases hv with (⟨pv, sv⟩ | ⟨qv, sv⟩) | wv
    · exact hP u v h pu pv
    · exact su (hcl v u h' sv (Or.inl pu))
    · exact su (hWP v u h' wv pu)
    · exact sv (hcl u v h su (Or.inl pv))
    · exact hQ u v h qu qv
    · exact hWQ v u h' wv qu su
    · exact sv (hWP u v h wu pv)
    · exact hWQ u v h wu qv sv
    · exact hW u v h wu wv
  · intro u v h hu hv
    have h' := adj_swap h
    rcases hu with ⟨qu, su⟩ | ⟨pu, su⟩ <;> rcases hv with ⟨qv, sv⟩ | ⟨pv, sv⟩
    · exact hQ u v h qu qv
    · exact su (hcl v u h' sv (Or.inr qu))
    · exact sv (hcl u v h su (Or.inr qv))
    · exact hP u v h pu pv

theorem g66_of_adj {u v : Fin n} (h : adj m u v = true) : G66 m A u v :=
  c66.2 (Or.inl (c19.2 (Or.inr h)))

theorem g60_mono {u v : Fin n} (h : A.e60 u v) : G60 m A u v := c60.2 (Or.inl (c18.2 (Or.inl h)))
theorem g66_mono {u v : Fin n} (h : A.e66 u v) : G66 m A u v := c66.2 (Or.inl (c19.2 (Or.inl h)))

theorem nc_self : NC m (G33 m A) A ↔
    (∀ x y, G60 m A x y → A.e60 x y) ∧ (∀ x y, G66 m A x y → A.e66 x y) := Iff.rfl

theorem stable60 (h : ¬ G70 m A) : ∀ x y, G60 m A x y → A.e60 x y := by
  intro x y hxy
  by_contra hne
  exact h (c70.2 ⟨y, x, hxy, hne⟩)

theorem stable66 (h : ¬ G74 m A) : ∀ x y, G66 m A x y → A.e66 x y := by
  intro x y hxy
  by_contra hne
  exact h (c74.2 ⟨y, x, hxy, hne⟩)

theorem nc_congr {Q Q' : Fin n → Prop} {B : Ab n} (hQ : Q = Q') (h60 : A.e60 = B.e60)
    (h66 : A.e66 = B.e66) (h : NC m Q A) : NC m Q' B := by
  subst hQ
  have e18 : G18 m A = G18 m B := by
    funext x y; exact propext (by rw [c18, c18, h60])
  have e19 : G19 m A = G19 m B := by
    funext x y; exact propext (by rw [c19, c19, h66])
  have e53 : G53 m A = G53 m B := by
    funext x y; exact propext (by rw [c53, c53, e18])
  have e66 : G66 m A = G66 m B := by
    funext x y; exact propext (by rw [c66, c66, e18, e19])
  unfold NC at h ⊢
  rw [e18, e19, e53, e66, h60, h66] at h
  exact h

theorem g33_of_not25 (h : ¬ G25 m A) (x : Fin n) : G33 m A x ↔ x.val = 0 := by
  rw [c33]
  have hx := x.isLt
  constructor
  · rintro ⟨_, h2⟩
    by_contra hne
    exact h2 ⟨⟨0, by omega⟩, Or.inr h, by rw [Fin.lt_iff_val_lt_val]; show 0 < x.val; omega⟩
  · intro hx0
    refine ⟨Or.inr h, ?_⟩
    rintro ⟨v, _, hv⟩
    rw [Fin.lt_iff_val_lt_val] at hv
    omega

theorem g25_of_single {p : Fin n} (hp : ∀ x, A.piv x ↔ x = p) : G25 m A ↔ p.val + 1 < n := by
  rw [c25]
  constructor
  · rintro ⟨v, w, hw, hv⟩
    rw [(hp w).1 hw, Fin.lt_iff_val_lt_val] at hv
    have := v.isLt
    omega
  · intro hlt
    exact ⟨⟨p.val + 1, hlt⟩, p, (hp p).2 rfl, by
      rw [Fin.lt_iff_val_lt_val]; show p.val < p.val + 1; omega⟩

theorem g33_succ {p : Fin n} (hp : ∀ x, A.piv x ↔ x = p) (hlt : p.val + 1 < n) (x : Fin n) :
    G33 m A x ↔ x.val = p.val + 1 := by
  have h24 : ∀ v : Fin n, (∃ w, A.piv w ∧ w < v) ↔ p.val < v.val := fun v =>
    ⟨fun ⟨w, hw, hv⟩ => by rw [(hp w).1 hw, Fin.lt_iff_val_lt_val] at hv; exact hv,
     fun hv => ⟨p, (hp p).2 rfl, by rw [Fin.lt_iff_val_lt_val]; exact hv⟩⟩
  have h25 : G25 m A := (g25_of_single hp).2 hlt
  rw [c33]
  simp only [h24, h25, not_true_eq_false, or_false]
  simp only [not_exists, not_and, Fin.lt_iff_val_lt_val]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    exact h2 ⟨p.val + 1, hlt⟩ (by show p.val < p.val + 1; omega)
      (by show p.val + 1 < x.val; omega)
  · intro hx
    refine ⟨by omega, fun v hv hvx => ?_⟩
    omega

theorem g33_last {p : Fin n} (hp : ∀ x, A.piv x ↔ x = p) (hlt : ¬ p.val + 1 < n) (x : Fin n) :
    G33 m A x ↔ x.val = 0 :=
  g33_of_not25 (fun h => hlt ((g25_of_single hp).1 h)) x

theorem g33_single (hn : 0 < n) (hP : PivOK A) : ∃ q : Fin n, ∀ x, G33 m A x ↔ x = q := by
  have key : ∀ k, k < n → (∀ x : Fin n, G33 m A x ↔ x.val = k) → ∃ q : Fin n, ∀ x, G33 m A x ↔ x = q :=
    fun k hk h => ⟨⟨k, hk⟩, fun x => by rw [h x, Fin.ext_iff]⟩
  rcases hP with h0 | ⟨p, hp⟩
  · have h25 : ¬ G25 m A := fun h => by
      obtain ⟨v, w, hw, _⟩ := c25.1 h
      exact h0 w hw
    exact key 0 hn (g33_of_not25 h25)
  · by_cases hlt : p.val + 1 < n
    · exact key _ hlt (g33_succ hp hlt)
    · exact key 0 (by have := p.isLt; omega) (g33_last hp hlt)

theorem g33_congr {B : Ab n} (h : A.piv = B.piv) : G33 m A = G33 m B := by
  funext x
  apply propext
  rw [c33, c33, c25, c25, h]

theorem sym18 (hI : Inv m A) {x y : Fin n} (h : G18 m A x y) : G18 m A y x := by
  rcases c18.1 h with h | h
  · exact c18.2 (Or.inl (hI.s60 _ _ h))
  · exact c18.2 (Or.inr h.symm)

theorem sym19 (hI : Inv m A) {x y : Fin n} (h : G19 m A x y) : G19 m A y x := by
  rcases c19.1 h with h | h
  · exact c19.2 (Or.inl (hI.s66 _ _ h))
  · exact c19.2 (Or.inr (adj_swap h))

theorem sym60 (hI : Inv m A) {x y : Fin n} (h : G60 m A x y) : G60 m A y x := by
  rcases c60.1 h with h | h | ⟨⟨hx, hy⟩, w, hw, h1, h2⟩
  · exact c60.2 (Or.inl (sym18 hI h))
  · obtain ⟨v, h1, h2⟩ := c53.1 h
    exact c60.2 (Or.inr (Or.inl (c53.2 ⟨v, sym18 hI h2, sym18 hI h1⟩)))
  · exact c60.2 (Or.inr (Or.inr ⟨⟨hy, hx⟩, w, hw, sym19 hI h2, sym19 hI h1⟩))

theorem sym66 (hI : Inv m A) {x y : Fin n} (h : G66 m A x y) : G66 m A y x := by
  rcases c66.1 h with h | ⟨v, h1, h2⟩ | ⟨v, h1, h2⟩
  · exact c66.2 (Or.inl (sym19 hI h))
  · exact c66.2 (Or.inr (Or.inr ⟨v, sym19 hI h2, sym18 hI h1⟩))
  · exact c66.2 (Or.inr (Or.inl ⟨v, sym18 hI h2, sym19 hI h1⟩))

theorem closed (hI : Inv m A) (h80 : A.f80) :
    (∀ x y, G60 m A x y → A.e60 x y) ∧ (∀ x y, G66 m A x y → A.e66 x y) :=
  nc_self.1 (hI.frozen h80)

theorem g137_unique {b b' : Fin n} (hb : G137 m A b) (hb' : G137 m A b') : b = b' := by
  obtain ⟨_, h1, h1'⟩ := c137.1 hb
  obtain ⟨_, h2, h2'⟩ := c137.1 hb'
  rcases lt_trichotomy b b' with h | h | h
  · exact (h2' ⟨b, h1, h⟩).elim
  · exact h
  · exact (h1' ⟨b', h2, h⟩).elim

theorem cls_rel (hI : Inv m A) {a a' : Fin n} (ha : G141 m A a) (ha' : G141 m A a') :
    A.e60 a a' ∧ A.f80 ∧ ¬ ∃ v, A.e66 v v := by
  obtain ⟨b, hab, hb⟩ := c141.1 ha
  obtain ⟨b', hab', hb'⟩ := c141.1 ha'
  obtain rfl := g137_unique hb hb'
  obtain ⟨h80, h86, _⟩ := c90.1 (c137.1 hb).1
  have hcl := closed hI h80
  refine ⟨hcl.1 _ _ (c60.2 (Or.inr (Or.inl (c53.2 ⟨b, c18.2 (Or.inl (hcl.1 _ _ hab)),
    c18.2 (Or.inl (hI.s60 _ _ (hcl.1 _ _ hab')))⟩)))), h80, ?_⟩
  rintro ⟨v, hv⟩
  exact h86 (c86.2 ⟨v, g66_mono hv⟩)

theorem cls_indep (hI : Inv m A) : Indep m (G141 m A) := by
  intro a a' h ha ha'
  obtain ⟨h60, h80, hloop⟩ := cls_rel hI ha ha'
  have hcl := closed hI h80
  have h66 : A.e66 a a' := hcl.2 _ _ (g66_of_adj h)
  exact hloop ⟨a, hcl.2 _ _ (c66.2 (Or.inr (Or.inr ⟨a', c19.2 (Or.inl h66),
    c18.2 (Or.inl (hI.s60 _ _ h60))⟩)))⟩

theorem cls_nbr (hI : Inv m A) {a a' v : Fin n} (ha : G141 m A a) (ha' : G141 m A a')
    (h : G66 m A a v) : G66 m A a' v := by
  obtain ⟨h60, h80, _⟩ := cls_rel hI ha' ha
  have hcl := closed hI h80
  exact c66.2 (Or.inr (Or.inl ⟨a, c18.2 (Or.inl h60), c19.2 (Or.inl (hcl.2 _ _ h))⟩))

theorem cls_stuck (hI : Inv m A) {a w : Fin n} (hw : G150 m A w) (ha : G141 m A a) :
    G111 m A a := by
  obtain ⟨hw1, hw2⟩ := c150.1 hw
  obtain ⟨⟨h1, h2⟩, h3⟩ := c111.1 hw2
  obtain ⟨v1, e1, f1⟩ := c99.1 h1
  obtain ⟨v2, e2, f2⟩ := c103.1 h2
  obtain ⟨v3, e3, f3⟩ := c107.1 h3
  exact c111.2 ⟨⟨c99.2 ⟨v1, cls_nbr hI hw1 ha e1, f1⟩, c103.2 ⟨v2, cls_nbr hI hw1 ha e2, f2⟩⟩,
    c107.2 ⟨v3, cls_nbr hI hw1 ha e3, f3⟩⟩

theorem indep150 (hI : Inv m A) : Indep m (G150 m A) :=
  indep_mono (cls_indep hI) (fun _ h => (c150.1 h).1)

theorem nb155 (hI : Inv m A) {u v : Fin n} (h : adj m u v = true) (hu : G150 m A u) :
    G155 m A v :=
  c155.2 ⟨u, g66_of_adj (adj_swap h), hu⟩

theorem proper_next (hI : Inv m A) :
    Indep m (G226 m A) ∧ Indep m (G236 m A) ∧ Indep m (G244 m A) := by
  by_cases hK : G151 m A
  ·
    obtain ⟨w, hw⟩ := c151.1 hK
    have n143 : ∀ x, ¬ G143 m A x := fun x h =>
      (c143.1 h).2 (c111.1 (cls_stuck hI hw (c143.1 h).1)).1.1
    have n146 : ∀ x, ¬ G146 m A x := fun x h =>
      (c146.1 h).2.2 (c111.1 (cls_stuck hI hw (c146.1 h).1)).1.2
    have n149 : ∀ x, ¬ G149 m A x := fun x h =>
      (c149.1 h).2.2 (c111.1 (cls_stuck hI hw (c149.1 h).1)).2
    by_cases h196 : G196 m A
    · obtain ⟨h192, h194⟩ := c196.1 h196
      have h190 := (c192.1 h192).2
      have h202 : ¬ G202 m A := fun h => (c202.1 h).1.2 h196
      have h209 : ¬ G209 m A := fun h => (c209.1 h).1.2.1 h196
      have hcl : ∀ u v : Fin n, adj m u v = true → A.k1 u → (A.c1 v ∨ A.c2 v) → A.k1 v := by
        intro u v h hu hc
        by_contra hk
        exact h190 (c190.2 (Or.inl (Or.inl ⟨v, c165.2 (Or.inr ⟨hc, u, g66_of_adj (adj_swap h), hu⟩), hk⟩)))
      have hWP : ∀ u v : Fin n, adj m u v = true → G150 m A u → A.c1 v → A.k1 v := by
        intro u v h hu hc
        by_contra hk
        exact h190 (c190.2 (Or.inl (Or.inl ⟨v, c165.2 (Or.inl (Or.inr ⟨nb155 hI h hu, hc⟩)), hk⟩)))
      have hWQ : ∀ u v : Fin n, adj m u v = true → G150 m A u → A.c2 v → ¬ A.k1 v :=
        fun u v h hu hc hk => h194 ⟨v, hk, nb155 hI h hu, hc⟩
      obtain ⟨i1, i2⟩ := indep_swap hI.p1 hI.p2 (indep150 hI) hcl hWP hWQ
      refine ⟨indep_mono i1 fun x hx => ?_, indep_mono i2 fun x hx => ?_,
        indep_mono hI.p3 fun x hx => ?_⟩
      · have := n143 x; rw [c226] at hx; beta_reduce; tauto
      · have := n146 x; rw [c236] at hx; beta_reduce; tauto
      · have := n149 x; rw [c244] at hx; beta_reduce; tauto
    by_cases h202 : G202 m A
    · obtain ⟨⟨h192, _⟩, h200⟩ := c202.1 h202
      have h190 := (c192.1 h192).2
      have h209 : ¬ G209 m A := fun h => (c209.1 h).1.2.2 h202
      have hcl : ∀ u v : Fin n, adj m u v = true → A.k2 u → (A.c1 v ∨ A.c3 v) → A.k2 v := by
        intro u v h hu hc
        by_contra hk
        exact h190 (c190.2 (Or.inl (Or.inr ⟨v, c175.2 (Or.inr ⟨hc, u, g66_of_adj (adj_swap h), hu⟩), hk⟩)))
      have hWP : ∀ u v : Fin n, adj m u v = true → G150 m A u → A.c1 v → A.k2 v := by
        intro u v h hu hc
        by_contra hk
        exact h190 (c190.2 (Or.inl (Or.inr ⟨v, c175.2 (Or.inl (Or.inr ⟨nb155 hI h hu, hc⟩)), hk⟩)))
      have hWQ : ∀ u v : Fin n, adj m u v = true → G150 m A u → A.c3 v → ¬ A.k2 v :=
        fun u v h hu hc hk => h200 ⟨v, hk, nb155 hI h hu, hc⟩
      obtain ⟨i1, i3⟩ := indep_swap hI.p1 hI.p3 (indep150 hI) hcl hWP hWQ
      refine ⟨indep_mono i1 fun x hx => ?_, indep_mono hI.p2 fun x hx => ?_,
        indep_mono i3 fun x hx => ?_⟩
      · have := n143 x; rw [c226] at hx; beta_reduce; tauto
      · have := n146 x; rw [c236] at hx; beta_reduce; tauto
      · have := n149 x; rw [c244] at hx; beta_reduce; tauto
    by_cases h209 : G209 m A
    · obtain ⟨⟨h192, _⟩, h207⟩ := c209.1 h209
      have h190 := (c192.1 h192).2
      have hcl : ∀ u v : Fin n, adj m u v = true → A.k3 u → (A.c2 v ∨ A.c3 v) → A.k3 v := by
        intro u v h hu hc
        by_contra hk
        exact h190 (c190.2 (Or.inr ⟨v, c185.2 (Or.inr ⟨hc, u, g66_of_adj (adj_swap h), hu⟩), hk⟩))
      have hWP : ∀ u v : Fin n, adj m u v = true → G150 m A u → A.c2 v → A.k3 v := by
        intro u v h hu hc
        by_contra hk
        exact h190 (c190.2 (Or.inr ⟨v, c185.2 (Or.inl (Or.inr ⟨nb155 hI h hu, hc⟩)), hk⟩))
      have hWQ : ∀ u v : Fin n, adj m u v = true → G150 m A u → A.c3 v → ¬ A.k3 v :=
        fun u v h hu hc hk => h207 ⟨v, hk, nb155 hI h hu, hc⟩
      obtain ⟨i2, i3⟩ := indep_swap hI.p2 hI.p3 (indep150 hI) hcl hWP hWQ
      refine ⟨indep_mono hI.p1 fun x hx => ?_, indep_mono i2 fun x hx => ?_,
        indep_mono i3 fun x hx => ?_⟩
      · have := n143 x; rw [c226] at hx; beta_reduce; tauto
      · have := n146 x; rw [c236] at hx; beta_reduce; tauto
      · have := n149 x; rw [c244] at hx; beta_reduce; tauto
    refine ⟨indep_mono hI.p1 fun x hx => ?_, indep_mono hI.p2 fun x hx => ?_,
      indep_mono hI.p3 fun x hx => ?_⟩
    · have := n143 x; rw [c226] at hx; beta_reduce; tauto
    · have := n146 x; rw [c236] at hx; beta_reduce; tauto
    · have := n149 x; rw [c244] at hx; beta_reduce; tauto
  ·
    have h192 : ¬ G192 m A := fun h => hK (c192.1 h).1
    have h196 : ¬ G196 m A := fun h => h192 (c196.1 h).1
    have h202 : ¬ G202 m A := fun h => h192 (c202.1 h).1.1
    have h209 : ¬ G209 m A := fun h => h192 (c209.1 h).1.1
    refine ⟨indep_mono (indep_add hI.p1 (indep_mono (cls_indep hI) fun _ h => (c143.1 h).1) ?_)
        fun x hx => ?_,
      indep_mono (indep_add hI.p2 (indep_mono (cls_indep hI) fun _ h => (c146.1 h).1) ?_)
        fun x hx => ?_,
      indep_mono (indep_add hI.p3 (indep_mono (cls_indep hI) fun _ h => (c149.1 h).1) ?_)
        fun x hx => ?_⟩
    · intro u v h hu hv
      exact (c143.1 hu).2 (c99.2 ⟨v, g66_of_adj h, hv⟩)
    · show A.c1 x ∨ G143 m A x
      rw [c226] at hx; tauto
    · intro u v h hu hv
      exact (c146.1 hu).2.2 (c103.2 ⟨v, g66_of_adj h, hv⟩)
    · show A.c2 x ∨ G146 m A x
      rw [c236] at hx; tauto
    · intro u v h hu hv
      exact (c149.1 hu).2.2 (c107.2 ⟨v, g66_of_adj h, hv⟩)
    · show A.c3 x ∨ G149 m A x
      rw [c244] at hx; tauto

theorem piv_next (hI : Inv m A) : PivOK (next m A) := by
  show (∀ x, ¬ G37 m A x) ∨ ∃ p, ∀ x, G37 m A x ↔ x = p
  by_cases h80 : A.f80
  · rcases hI.piv with h | ⟨p, hp⟩
    · exact Or.inl fun x hx => by have := h x; rw [c37] at hx; tauto
    · exact Or.inr ⟨p, fun x => by rw [c37, ← hp x]; tauto⟩
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact Or.inl fun x => x.elim0
    obtain ⟨q, hq⟩ := g33_single (m := m) hn hI.piv
    exact Or.inr ⟨q, fun x => by rw [c37, ← hq x]; tauto⟩

theorem nc_of_quiet (h70 : ¬ G70 m A) (h74 : ¬ G74 m A) : NC m (G33 m A) A :=
  nc_self.2 ⟨stable60 h70, stable66 h74⟩

theorem e60_next (h70 : ¬ G70 m A) : G60 m A = A.e60 := by
  funext x y; exact propext ⟨stable60 h70 x y, g60_mono⟩

theorem e66_next (h74 : ¬ G74 m A) : G66 m A = A.e66 := by
  funext x y; exact propext ⟨stable66 h74 x y, g66_mono⟩

theorem sweep_next (hI : Inv m A) : ¬ (next m A).f80 → ¬ (next m A).f83 → ∀ p,
    (next m A).piv p → ∀ q : Fin n, 0 < q.val → q ≤ p → NC m (· = q) (next m A) := by
  intro n80 n83 p hp q hq hqp
  change ¬ G80 m A at n80
  change ¬ G83 m A at n83
  change G37 m A p at hp
  have f80 : ¬ A.f80 := fun h => n80 (c80.2 (Or.inl h))
  have hp33 : G33 m A p := by rw [c37] at hp; tauto
  rcases hI.piv with h0 | ⟨p0, hp0⟩
  · have h25 : ¬ G25 m A := fun h => by
      obtain ⟨v, w, hw, _⟩ := c25.1 h
      exact h0 w hw
    have := (g33_of_not25 h25 p).1 hp33
    rw [Fin.le_iff_val_le_val] at hqp
    omega
  · by_cases hlt : p0.val + 1 < n
    · have h25 : G25 m A := (g25_of_single hp0).2 hlt
      have hpv := (g33_succ hp0 hlt p).1 hp33
      have h76 : ¬ G76 m A := fun h => n83 (c83.2 ⟨⟨n80, h25⟩, h⟩)
      have n83' : ¬ A.f83 := fun h => h76 (c76.2 (Or.inl h))
      have h70 : ¬ G70 m A := fun h => h76 (c76.2 (Or.inr (Or.inl h)))
      have h74 : ¬ G74 m A := fun h => h76 (c76.2 (Or.inr (Or.inr h)))
      have base : NC m (· = q) A := by
        by_cases hqe : q.val = p.val
        · have hQ : G33 m A = (· = q) := by
            funext x; apply propext
            rw [g33_succ hp0 hlt x, Fin.ext_iff]; constructor <;> intro h <;> omega
          rw [← hQ]; exact nc_of_quiet h70 h74
        · refine hI.sweep f80 n83' p0 ((hp0 p0).2 rfl) q hq ?_
          rw [Fin.le_iff_val_le_val] at hqp ⊢
          omega
      exact nc_congr rfl (e60_next h70).symm (e66_next h74).symm base
    · have := (g33_last hp0 hlt p).1 hp33
      rw [Fin.le_iff_val_le_val] at hqp
      omega

theorem frozen_next (hI : Inv m A) : (next m A).f80 → NC m (G33 m (next m A)) (next m A) := by
  intro h80'
  change G80 m A at h80'
  by_cases h80 : A.f80
  · have hcl := closed hI h80
    have e60 : G60 m A = A.e60 := by
      funext x y; exact propext ⟨hcl.1 x y, g60_mono⟩
    have e66 : G66 m A = A.e66 := by
      funext x y; exact propext ⟨hcl.2 x y, g66_mono⟩
    have epiv : G37 m A = A.piv := by
      funext x; apply propext; rw [c37]; tauto
    have e33 : G33 m A = G33 m (next m A) := g33_congr epiv.symm
    exact nc_congr e33 e60.symm e66.symm (hI.frozen h80)
  · obtain ⟨⟨⟨v, hv⟩, h25⟩, h76⟩ := (c80.1 h80').resolve_left h80
    have n83 : ¬ A.f83 := fun h => h76 (c76.2 (Or.inl h))
    have h70 : ¬ G70 m A := fun h => h76 (c76.2 (Or.inr (Or.inl h)))
    have h74 : ¬ G74 m A := fun h => h76 (c76.2 (Or.inr (Or.inr h)))
    rcases hI.piv with h0 | ⟨p0, hp0⟩
    · exact (h0 v hv).elim
    have hlt : ¬ p0.val + 1 < n := fun h => h25 ((g25_of_single hp0).2 h)

    have hz : 0 < n := by have := p0.isLt; omega
    have hpiv' : ∀ x, (next m A).piv x ↔ x = ⟨0, hz⟩ := by
      intro x
      change G37 m A x ↔ _
      rw [c37, g33_last hp0 hlt x, Fin.ext_iff]
      simp [h80]
    have e60 := e60_next h70
    have e66 := e66_next h74
    by_cases h1 : 1 < n
    · have hQ : G33 m (next m A) = (· = (⟨1, h1⟩ : Fin n)) := by
        funext x; apply propext
        simp [g33_succ hpiv' h1 x, Fin.ext_iff]
      rw [hQ]
      exact nc_congr rfl e60.symm e66.symm
        (hI.sweep h80 n83 p0 ((hp0 p0).2 rfl) ⟨1, h1⟩ (by show (0 : ℕ) < 1; omega)
          (by have := p0.isLt; rw [Fin.le_iff_val_le_val]; show 1 ≤ p0.val; omega))
    · have hQ : G33 m (next m A) = G33 m A := by
        funext x; apply propext
        rw [g33_last hpiv' (by show ¬ 0 + 1 < n; omega) x, g33_last hp0 hlt x]
      rw [hQ]
      exact nc_congr rfl e60.symm e66.symm (nc_of_quiet h70 h74)

theorem inv_next (hI : Inv m A) : Inv m (next m A) :=
  ⟨fun _ _ h => sym60 hI h, fun _ _ h => sym66 hI h, (proper_next hI).1, (proper_next hI).2.1,
   (proper_next hI).2.2, piv_next hI, sweep_next hI, frozen_next hI⟩

end

section
variable {n : ℕ}

def A0 : Ab n := ⟨fun _ => False, fun _ _ => False, fun _ _ => False, False, False, False,
  fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

theorem inv_init (m : ℕ) : Inv m (A0 : Ab n) :=
  ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim,
   fun _ _ _ h => h.elim, Or.inl fun _ h => h, fun _ _ _ h => h.elim, fun h => h.elim⟩

theorem clearRel (i : ℕ) : getRel (template.map fun _ => 0) i = 0 := by
  simp only [getRel, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases template[i - 1]? <;> rfl

theorem rep_init : Rep (template.map fun _ => 0) (A0 : Ab n) := by
  constructor <;> intro x y z <;> simp only [Holds, clearRel, Nat.zero_testBit] <;> simp [A0]

theorem good_iter (m k : ℕ) (s : List ℕ) (h : ∃ A : Ab n, Rep s A ∧ Inv m A) :
    ∃ A : Ab n, Rep (iter n 3 m template k s) A ∧ Inv m A := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    obtain ⟨A, hR, hI⟩ := h
    exact ih _ ⟨next m A, rep_next hR, inv_next hI⟩

theorem iter_succ' (m k : ℕ) (s : List ℕ) :
    iter n 3 m template (k + 1) s =
      UniformTemplate.round n 3 m template (iter n 3 m template k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (UniformTemplate.round n 3 m template s)

end

theorem encode (f : ℕ → ℕ) (hf : ∀ i, f i < 3) (k : ℕ) :
    ∃ code, code < 3 ^ k ∧ ∀ i < k, dig 3 code (i + 1) = f i := by
  induction k generalizing f with
  | zero => exact ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨c, hc, hd⟩ := ih (fun i => f (i + 1)) (fun i => hf _)
    have h0 := hf 0
    refine ⟨f 0 + 3 * c, by rw [pow_succ]; omega, fun i hi => ?_⟩
    cases i with
    | zero =>
      show (f 0 + 3 * c) / 3 ^ 0 % 3 = f 0
      rw [pow_zero, Nat.div_one]; omega
    | succ i =>
      show (f 0 + 3 * c) / 3 ^ (i + 1) % 3 = f (i + 1)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, (by omega : (f 0 + 3 * c) / 3 = c)]
      exact hd i (by omega)

set_option maxRecDepth 20000 in
theorem sound (n m : ℕ) (hn : 1 ≤ n) (ha : answer n 3 m template = true) :
    threeCol n m = true := by
  classical
  have len : template.length = 254 := rfl
  have pos : 0 < 254 * n ^ 3 := by positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  unfold answer at ha
  rw [len, hk, beq_iff_eq, iter_succ'] at ha
  obtain ⟨A, hR, hI⟩ := good_iter (n := n) m k _ ⟨A0, rep_init, inv_init m⟩
  have cover : ∀ x : Fin n, (G226 m A x ∨ G236 m A x) ∨ G244 m A x := by
    intro x
    have hb : Holds (UniformTemplate.round n 3 m template
        (iter n 3 m template k (template.map fun _ => 0))) 254 x x x := by
      unfold Holds
      rw [ha]
      simp [Nat.testBit_two_pow_sub_one, pack_lt]
    exact (c254.1 ((S254 hR).1 hb)).2
  have proper := proper_next hI
  let col : Fin n → ℕ := fun x => if G226 m A x then 0 else if G236 m A x then 1 else 2
  have key : ∀ u : Fin n, (col u = 0 ∧ G226 m A u) ∨ (col u = 1 ∧ G236 m A u) ∨
      (col u = 2 ∧ G244 m A u) := by
    intro u
    have hc := cover u
    by_cases h1 : G226 m A u
    · exact Or.inl ⟨by simp only [col, if_pos h1], h1⟩
    · by_cases h2 : G236 m A u
      · exact Or.inr (Or.inl ⟨by simp only [col, if_neg h1, if_pos h2], h2⟩)
      · exact Or.inr (Or.inr ⟨by simp only [col, if_neg h1, if_neg h2],
          hc.resolve_left (fun h => h.elim h1 h2)⟩)
  have pr : ∀ u v : Fin n, adj m u v = true → col u ≠ col v := by
    intro u v h he
    rcases key u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases key v with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> (try omega)
    · exact proper.1 u v h h2 h4
    · exact proper.2.1 u v h h2 h4
    · exact proper.2.2 u v h h2 h4
  have colLt : ∀ u, col u < 3 := by
    intro u; rcases key u with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  obtain ⟨code, hcode, hdig⟩ := encode (fun i => if h : i < n then col ⟨i, h⟩ else 0)
    (fun i => by by_cases h : i < n <;> simp [h, colLt]) n
  simp only [threeCol, List.any_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨code, hcode, fun u hu v hv => ?_⟩
  have du := hdig u hu
  have dv := hdig v hv
  simp only [hu, hv, dite_true] at du dv
  rw [du, dv]
  by_cases h : adj m u v = true
  · have := pr ⟨u, hu⟩ ⟨v, hv⟩ h
    simp [h, this]
  · simp [h]

end PEqualNP.Outside.L_lib_7485

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_7485 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 37, PEqualNP.UniformTemplate.Rule.prev 60, PEqualNP.UniformTemplate.Rule.prev 66, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 80, PEqualNP.UniformTemplate.Rule.prev 226, PEqualNP.UniformTemplate.Rule.prev 236, PEqualNP.UniformTemplate.Rule.prev 244, PEqualNP.UniformTemplate.Rule.prev 246, PEqualNP.UniformTemplate.Rule.prev 248, PEqualNP.UniformTemplate.Rule.prev 249, PEqualNP.UniformTemplate.Rule.prev 250, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 2 13, PEqualNP.UniformTemplate.Rule.or 3 17, PEqualNP.UniformTemplate.Rule.ex 1 1, PEqualNP.UniformTemplate.Rule.and 13 1, PEqualNP.UniformTemplate.Rule.ex 1 21, PEqualNP.UniformTemplate.Rule.and 22 16, PEqualNP.UniformTemplate.Rule.ex 2 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.or 24 26, PEqualNP.UniformTemplate.Rule.and 13 27, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.and 29 16, PEqualNP.UniformTemplate.Rule.ex 2 30, PEqualNP.UniformTemplate.Rule.not 31, PEqualNP.UniformTemplate.Rule.and 27 32, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 35 33, PEqualNP.UniformTemplate.Rule.or 34 36, PEqualNP.UniformTemplate.Rule.and 33 19, PEqualNP.UniformTemplate.Rule.ex 1 38, PEqualNP.UniformTemplate.Rule.and 13 39, PEqualNP.UniformTemplate.Rule.ex 2 40, PEqualNP.UniformTemplate.Rule.and 15 39, PEqualNP.UniformTemplate.Rule.ex 2 42, PEqualNP.UniformTemplate.Rule.and 15 18, PEqualNP.UniformTemplate.Rule.ex 2 44, PEqualNP.UniformTemplate.Rule.and 14 18, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.and 15 19, PEqualNP.UniformTemplate.Rule.ex 2 48, PEqualNP.UniformTemplate.Rule.and 14 19, PEqualNP.UniformTemplate.Rule.ex 1 50, PEqualNP.UniformTemplate.Rule.and 45 47, PEqualNP.UniformTemplate.Rule.ex 3 52, PEqualNP.UniformTemplate.Rule.and 49 51, PEqualNP.UniformTemplate.Rule.and 43 54, PEqualNP.UniformTemplate.Rule.ex 3 55, PEqualNP.UniformTemplate.Rule.and 41 39, PEqualNP.UniformTemplate.Rule.and 57 56, PEqualNP.UniformTemplate.Rule.or 53 58, PEqualNP.UniformTemplate.Rule.or 18 59, PEqualNP.UniformTemplate.Rule.and 45 51, PEqualNP.UniformTemplate.Rule.ex 3 61, PEqualNP.UniformTemplate.Rule.and 49 47, PEqualNP.UniformTemplate.Rule.ex 3 63, PEqualNP.UniformTemplate.Rule.or 62 64, PEqualNP.UniformTemplate.Rule.or 19 65, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 60 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.ex 2 69, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 66 71, PEqualNP.UniformTemplate.Rule.ex 1 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.or 70 74, PEqualNP.UniformTemplate.Rule.or 4 75, PEqualNP.UniformTemplate.Rule.and 20 26, PEqualNP.UniformTemplate.Rule.not 76, PEqualNP.UniformTemplate.Rule.and 77 78, PEqualNP.UniformTemplate.Rule.or 5 79, PEqualNP.UniformTemplate.Rule.not 80, PEqualNP.UniformTemplate.Rule.and 81 25, PEqualNP.UniformTemplate.Rule.and 82 76, PEqualNP.UniformTemplate.Rule.and 13 66, PEqualNP.UniformTemplate.Rule.ex 1 84, PEqualNP.UniformTemplate.Rule.ex 2 85, PEqualNP.UniformTemplate.Rule.not 86, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 87 88, PEqualNP.UniformTemplate.Rule.and 5 89, PEqualNP.UniformTemplate.Rule.or 6 7, PEqualNP.UniformTemplate.Rule.or 6 8, PEqualNP.UniformTemplate.Rule.or 7 8, PEqualNP.UniformTemplate.Rule.or 91 8, PEqualNP.UniformTemplate.Rule.not 94, PEqualNP.UniformTemplate.Rule.and 13 6, PEqualNP.UniformTemplate.Rule.ex 1 96, PEqualNP.UniformTemplate.Rule.and 66 97, PEqualNP.UniformTemplate.Rule.ex 2 98, PEqualNP.UniformTemplate.Rule.and 13 7, PEqualNP.UniformTemplate.Rule.ex 1 100, PEqualNP.UniformTemplate.Rule.and 66 101, PEqualNP.UniformTemplate.Rule.ex 2 102, PEqualNP.UniformTemplate.Rule.and 13 8, PEqualNP.UniformTemplate.Rule.ex 1 104, PEqualNP.UniformTemplate.Rule.and 66 105, PEqualNP.UniformTemplate.Rule.ex 2 106, PEqualNP.UniformTemplate.Rule.and 99 103, PEqualNP.UniformTemplate.Rule.and 99 107, PEqualNP.UniformTemplate.Rule.and 103 107, PEqualNP.UniformTemplate.Rule.and 108 107, PEqualNP.UniformTemplate.Rule.and 95 111, PEqualNP.UniformTemplate.Rule.or 108 109, PEqualNP.UniformTemplate.Rule.or 113 110, PEqualNP.UniformTemplate.Rule.and 95 114, PEqualNP.UniformTemplate.Rule.or 99 103, PEqualNP.UniformTemplate.Rule.or 116 107, PEqualNP.UniformTemplate.Rule.and 95 117, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.ex 1 115, PEqualNP.UniformTemplate.Rule.ex 1 118, PEqualNP.UniformTemplate.Rule.not 119, PEqualNP.UniformTemplate.Rule.and 122 115, PEqualNP.UniformTemplate.Rule.or 112 123, PEqualNP.UniformTemplate.Rule.not 120, PEqualNP.UniformTemplate.Rule.and 125 118, PEqualNP.UniformTemplate.Rule.not 121, PEqualNP.UniformTemplate.Rule.and 127 95, PEqualNP.UniformTemplate.Rule.or 126 128, PEqualNP.UniformTemplate.Rule.or 124 129, PEqualNP.UniformTemplate.Rule.and 13 130, PEqualNP.UniformTemplate.Rule.ex 1 131, PEqualNP.UniformTemplate.Rule.and 132 16, PEqualNP.UniformTemplate.Rule.ex 2 133, PEqualNP.UniformTemplate.Rule.not 134, PEqualNP.UniformTemplate.Rule.and 130 135, PEqualNP.UniformTemplate.Rule.and 90 136, PEqualNP.UniformTemplate.Rule.and 13 137, PEqualNP.UniformTemplate.Rule.ex 1 138, PEqualNP.UniformTemplate.Rule.and 60 139, PEqualNP.UniformTemplate.Rule.ex 2 140, PEqualNP.UniformTemplate.Rule.not 99, PEqualNP.UniformTemplate.Rule.and 141 142, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 99 144, PEqualNP.UniformTemplate.Rule.and 141 145, PEqualNP.UniformTemplate.Rule.not 107, PEqualNP.UniformTemplate.Rule.and 108 147, PEqualNP.UniformTemplate.Rule.and 141 148, PEqualNP.UniformTemplate.Rule.and 141 111, PEqualNP.UniformTemplate.Rule.ex 1 150, PEqualNP.UniformTemplate.Rule.and 13 150, PEqualNP.UniformTemplate.Rule.ex 1 152, PEqualNP.UniformTemplate.Rule.and 66 153, PEqualNP.UniformTemplate.Rule.ex 2 154, PEqualNP.UniformTemplate.Rule.and 155 6, PEqualNP.UniformTemplate.Rule.and 155 7, PEqualNP.UniformTemplate.Rule.and 155 8, PEqualNP.UniformTemplate.Rule.or 10 156, PEqualNP.UniformTemplate.Rule.and 13 10, PEqualNP.UniformTemplate.Rule.ex 1 160, PEqualNP.UniformTemplate.Rule.and 66 161, PEqualNP.UniformTemplate.Rule.ex 2 162, PEqualNP.UniformTemplate.Rule.and 91 163, PEqualNP.UniformTemplate.Rule.or 159 164, PEqualNP.UniformTemplate.Rule.not 10, PEqualNP.UniformTemplate.Rule.and 165 166, PEqualNP.UniformTemplate.Rule.ex 1 167, PEqualNP.UniformTemplate.Rule.or 11 156, PEqualNP.UniformTemplate.Rule.and 13 11, PEqualNP.UniformTemplate.Rule.ex 1 170, PEqualNP.UniformTemplate.Rule.and 66 171, PEqualNP.UniformTemplate.Rule.ex 2 172, PEqualNP.UniformTemplate.Rule.and 92 173, PEqualNP.UniformTemplate.Rule.or 169 174, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 175 176, PEqualNP.UniformTemplate.Rule.ex 1 177, PEqualNP.UniformTemplate.Rule.or 12 157, PEqualNP.UniformTemplate.Rule.and 13 12, PEqualNP.UniformTemplate.Rule.ex 1 180, PEqualNP.UniformTemplate.Rule.and 66 181, PEqualNP.UniformTemplate.Rule.ex 2 182, PEqualNP.UniformTemplate.Rule.and 93 183, PEqualNP.UniformTemplate.Rule.or 179 184, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 185 186, PEqualNP.UniformTemplate.Rule.ex 1 187, PEqualNP.UniformTemplate.Rule.or 168 178, PEqualNP.UniformTemplate.Rule.or 189 188, PEqualNP.UniformTemplate.Rule.not 190, PEqualNP.UniformTemplate.Rule.and 151 191, PEqualNP.UniformTemplate.Rule.and 10 157, PEqualNP.UniformTemplate.Rule.ex 1 193, PEqualNP.UniformTemplate.Rule.not 194, PEqualNP.UniformTemplate.Rule.and 192 195, PEqualNP.UniformTemplate.Rule.not 196, PEqualNP.UniformTemplate.Rule.and 192 197, PEqualNP.UniformTemplate.Rule.and 11 158, PEqualNP.UniformTemplate.Rule.ex 1 199, PEqualNP.UniformTemplate.Rule.not 200, PEqualNP.UniformTemplate.Rule.and 198 201, PEqualNP.UniformTemplate.Rule.not 202, PEqualNP.UniformTemplate.Rule.and 197 203, PEqualNP.UniformTemplate.Rule.and 192 204, PEqualNP.UniformTemplate.Rule.and 12 158, PEqualNP.UniformTemplate.Rule.ex 1 206, PEqualNP.UniformTemplate.Rule.not 207, PEqualNP.UniformTemplate.Rule.and 205 208, PEqualNP.UniformTemplate.Rule.not 209, PEqualNP.UniformTemplate.Rule.and 204 210, PEqualNP.UniformTemplate.Rule.and 192 211, PEqualNP.UniformTemplate.Rule.and 196 10, PEqualNP.UniformTemplate.Rule.and 202 11, PEqualNP.UniformTemplate.Rule.and 209 12, PEqualNP.UniformTemplate.Rule.or 213 214, PEqualNP.UniformTemplate.Rule.not 216, PEqualNP.UniformTemplate.Rule.and 6 217, PEqualNP.UniformTemplate.Rule.and 7 213, PEqualNP.UniformTemplate.Rule.or 218 219, PEqualNP.UniformTemplate.Rule.and 8 214, PEqualNP.UniformTemplate.Rule.or 220 221, PEqualNP.UniformTemplate.Rule.or 196 202, PEqualNP.UniformTemplate.Rule.and 223 150, PEqualNP.UniformTemplate.Rule.or 143 224, PEqualNP.UniformTemplate.Rule.or 222 225, PEqualNP.UniformTemplate.Rule.or 213 215, PEqualNP.UniformTemplate.Rule.not 227, PEqualNP.UniformTemplate.Rule.and 7 228, PEqualNP.UniformTemplate.Rule.and 6 213, PEqualNP.UniformTemplate.Rule.or 229 230, PEqualNP.UniformTemplate.Rule.and 8 215, PEqualNP.UniformTemplate.Rule.or 231 232, PEqualNP.UniformTemplate.Rule.and 209 150, PEqualNP.UniformTemplate.Rule.or 146 234, PEqualNP.UniformTemplate.Rule.or 233 235, PEqualNP.UniformTemplate.Rule.or 214 215, PEqualNP.UniformTemplate.Rule.not 237, PEqualNP.UniformTemplate.Rule.and 8 238, PEqualNP.UniformTemplate.Rule.and 6 214, PEqualNP.UniformTemplate.Rule.or 239 240, PEqualNP.UniformTemplate.Rule.and 7 215, PEqualNP.UniformTemplate.Rule.or 241 242, PEqualNP.UniformTemplate.Rule.or 243 149, PEqualNP.UniformTemplate.Rule.or 212 86, PEqualNP.UniformTemplate.Rule.or 9 245, PEqualNP.UniformTemplate.Rule.and 151 190, PEqualNP.UniformTemplate.Rule.and 247 165, PEqualNP.UniformTemplate.Rule.and 247 175, PEqualNP.UniformTemplate.Rule.and 247 185, PEqualNP.UniformTemplate.Rule.not 246, PEqualNP.UniformTemplate.Rule.or 226 236, PEqualNP.UniformTemplate.Rule.or 252 244, PEqualNP.UniformTemplate.Rule.and 251 253]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    PEqualNP.UniformTemplate.answer n 3 m T = true →
    PEqualNP.UniformTemplate.threeCol n m = true)) := by
  exact ⟨by decide, fun n m hn h => PEqualNP.Outside.L_lib_7485.sound n m hn h⟩
