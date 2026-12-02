import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7441
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]

theorem maskOf_ext {N : Nat} {p q : Nat → Bool} (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf, tb_maskOf]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp [ht]

theorem and_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem or_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem not_maskOf (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, tb_maskOf, tb_maskOf, Nat.testBit_two_pow_sub_one]
  cases decide (t < N) <;> cases p t <;> rfl

theorem maskOf_false (N : Nat) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf]; simp

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    maskOf N p = 2 ^ N - 1 ↔ ∀ t, t < N → p t = true := by
  constructor
  · intro h t ht
    have := congrArg (fun x => Nat.testBit x t) h
    simp only [tb_maskOf, Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq; intro t
    rw [tb_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

def enc (n x y z : Nat) : Nat := x + n * (y + n * z)

theorem dig_enc1 {n x y z : Nat} (hx : x < n) : dig n (enc n x y z) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y z : Nat} (hx : x < n) : enc n x y z / n = y + n * z := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_enc2 {n x y z : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y z) 2 = y := by
  have : dig n (enc n x y z) 2 = (enc n x y z / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 3 = z := by
  have : dig n (enc n x y z) 3 = (enc n x y z / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_two]
  rw [this, div_enc hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig_enc2 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z) 2 v = enc n x v z := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * (y + n * z) = (x + n * n * z) + y * n := by ring
  have h2 : x + n * (v + n * z) = (x + n * n * z) + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z) 3 v = enc n x y v := by
  unfold setDig
  rw [dig_enc3 hx hy hz]
  simp only [enc, show 3 - 1 = 2 from rfl]
  have h1 : x + n * (y + n * z) = (x + n * y) + z * n ^ 2 := by ring
  have h2 : x + n * (y + n * v) = (x + n * y) + v * n ^ 2 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_lt {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : y + n * z ≤ n - 1 + n * (n - 1) := by
    have := Nat.mul_le_mul_left n (show z ≤ n - 1 by omega); omega
  have h2 : x + n * (y + n * z) ≤ n - 1 + n * (n - 1 + n * (n - 1)) := by
    have := Nat.mul_le_mul_left n h1; omega
  have h3 : n - 1 + n * (n - 1 + n * (n - 1)) + 1 = n ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = enc n x y z := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = _ := by ring
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    rw [e2]; exact e1.symm

theorem exA (n : Nat) (P : Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => P (dig n s 1) (dig n s 2) && (dig n s 2 == dig n s 3))).testBit
        (setDig n t 2 v))
    = maskOf (n ^ 3) (fun t => P (dig n t 1) (dig n t 3)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc3 hx hy hz]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc2 v hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hv, dig_enc3 hx hv hz] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, h1, rfl⟩ := h
    exact h1
  · intro h
    refine ⟨z, hz, ?_⟩
    rw [setDig_enc2 z hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hz, dig_enc3 hx hz hz]
    simp [enc_lt hx hz hz, h]

theorem exB (n m : Nat) (P : Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => P (dig n s 1) (dig n s 3) && adj m (dig n s 3) (dig n s 2))).testBit
        (setDig n t 3 v))
    = maskOf (n ^ 3) (fun t => (List.range n).any fun w => P (dig n t 1) w && adj m w (dig n t 2)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc2 hx hy]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc3 v hx hy hz, tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, by simp [h.2.1, h.2.2]⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc3 v hx hy hz, tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv]
    simp only [Bool.and_eq_true] at h
    simp [enc_lt hx hy hv, h.1, h.2]

def rules : List Rule :=
      [Rule.E 1 2, Rule.eq 1 2, Rule.prev 16, Rule.prev 11, Rule.eq 2 3, Rule.and 3 5,
       Rule.ex 2 6, Rule.E 3 2, Rule.and 7 8, Rule.ex 3 9, Rule.or 1 10, Rule.and 4 5,
       Rule.ex 2 12, Rule.and 13 8, Rule.ex 3 14, Rule.or 2 15, Rule.and 11 2, Rule.not 17]

section
variable (n m : Nat) (O E : Nat → Nat → Bool)


def newO (u v : Nat) : Bool := adj m u v || (List.range n).any fun w => E u w && adj m w v
def newE (u v : Nat) : Bool := (u == v) || (List.range n).any fun w => O u w && adj m w v

def X : List Nat :=
  [ maskOf (n ^ 3) (fun t => adj m (dig n t 1) (dig n t 2)),
    maskOf (n ^ 3) (fun t => dig n t 1 == dig n t 2),
    maskOf (n ^ 3) (fun t => E (dig n t 1) (dig n t 2)),
    maskOf (n ^ 3) (fun t => O (dig n t 1) (dig n t 2)),
    maskOf (n ^ 3) (fun t => dig n t 2 == dig n t 3),
    maskOf (n ^ 3) (fun t => E (dig n t 1) (dig n t 2) && (dig n t 2 == dig n t 3)),
    maskOf (n ^ 3) (fun t => E (dig n t 1) (dig n t 3)),
    maskOf (n ^ 3) (fun t => adj m (dig n t 3) (dig n t 2)),
    maskOf (n ^ 3) (fun t => E (dig n t 1) (dig n t 3) && adj m (dig n t 3) (dig n t 2)),
    maskOf (n ^ 3) (fun t => (List.range n).any fun w => E (dig n t 1) w && adj m w (dig n t 2)),
    maskOf (n ^ 3) (fun t => newO n m E (dig n t 1) (dig n t 2)),
    maskOf (n ^ 3) (fun t => O (dig n t 1) (dig n t 2) && (dig n t 2 == dig n t 3)),
    maskOf (n ^ 3) (fun t => O (dig n t 1) (dig n t 3)),
    maskOf (n ^ 3) (fun t => O (dig n t 1) (dig n t 3) && adj m (dig n t 3) (dig n t 2)),
    maskOf (n ^ 3) (fun t => (List.range n).any fun w => O (dig n t 1) w && adj m w (dig n t 2)),
    maskOf (n ^ 3) (fun t => newE n m O (dig n t 1) (dig n t 2)),
    maskOf (n ^ 3) (fun t => newO n m E (dig n t 1) (dig n t 2) && (dig n t 1 == dig n t 2)),
    maskOf (n ^ 3) (fun t => !(newO n m E (dig n t 1) (dig n t 2) && (dig n t 1 == dig n t 2))) ]

end

theorem round_spec (n m : Nat) (prv : List Nat) (O E : Nat → Nat → Bool)
    (h11 : getRel prv 11 = maskOf (n ^ 3) (fun t => O (dig n t 1) (dig n t 2)))
    (h16 : getRel prv 16 = maskOf (n ^ 3) (fun t => E (dig n t 1) (dig n t 2))) :
    UniformTemplate.round n 3 m rules prv = X n m O E := by
  unfold UniformTemplate.round rules
  simp only [getRel] at h11 h16
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
  simp only [evalRule, getRel, h11, h16, List.getD_cons_succ, List.getD_cons_zero, Nat.add_one_sub_one]
  simp only [X, and_maskOf, or_maskOf, not_maskOf, exA n E, exA n O, exB n m E, exB n m O, newO, newE]

def OE (n m : Nat) : Nat → (Nat → Nat → Bool) × (Nat → Nat → Bool)
  | 0 => (fun _ _ => false, fun _ _ => false)
  | k + 1 => (newO n m (OE n m k).2, newE n m (OE n m k).1)

def Inv (n m k : Nat) (s : List Nat) : Prop :=
  getRel s 11 = maskOf (n ^ 3) (fun t => (OE n m k).1 (dig n t 1) (dig n t 2)) ∧
  getRel s 16 = maskOf (n ^ 3) (fun t => (OE n m k).2 (dig n t 1) (dig n t 2))

theorem inv_round (n m k : Nat) (s : List Nat) (h : Inv n m k s) :
    Inv n m (k + 1) (UniformTemplate.round n 3 m rules s) := by
  rw [round_spec n m s _ _ h.1 h.2]
  constructor <;> rfl

theorem inv_iter (n m : Nat) : ∀ j k (s : List Nat), Inv n m k s →
    Inv n m (k + j) (iter n 3 m rules j s) := by
  intro j
  induction j with
  | zero => intro k s h; simpa [iter] using h
  | succ j ih =>
    intro k s h
    have := ih (k + 1) _ (inv_round n m k s h)
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

theorem iter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n 3 m rl (k + 1) s = UniformTemplate.round n 3 m rl (iter n 3 m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (UniformTemplate.round n 3 m rl s)

theorem inv_zero (n m : Nat) : Inv n m 0 (rules.map fun _ => 0) := by
  constructor
  · show 0 = _; exact (maskOf_false _).symm
  · show 0 = _; exact (maskOf_false _).symm

theorem answer_iff (n m : Nat) (hn : 1 ≤ n) :
    answer n 3 m rules = true ↔ ∀ x, x < n → (OE n m (18 * n ^ 3)).1 x x = false := by
  have hK : 18 * n ^ 3 = (18 * n ^ 3 - 1) + 1 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    omega
  have hlen : rules.length * n ^ 3 = 18 * n ^ 3 := rfl
  unfold answer
  simp only [hlen]
  rw [hK, iter_succ']
  have hI := inv_iter n m (18 * n ^ 3 - 1) 0 _ (inv_zero n m)
  rw [Nat.zero_add] at hI
  rw [round_spec n m _ _ _ hI.1 hI.2]
  have hrl : rules.length = 18 := rfl
  simp only [hrl, beq_iff_eq]
  show maskOf (n ^ 3) _ = 2 ^ n ^ 3 - 1 ↔ _
  rw [maskOf_full]
  constructor
  · intro h x hx
    have := h (enc n x x 0) (enc_lt hx hx (by omega))
    rw [dig_enc1 hx, dig_enc2 hx hx] at this
    simpa [OE] using this
  · intro h t ht
    obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
    rw [dig_enc1 hx, dig_enc2 hx hy]
    by_cases hxy : x = y
    · subst hxy
      have := h x hx
      simp only [OE] at this
      simp [this]
    · simp [hxy]

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem adj_self (m u : Nat) : adj m u u = false := by
  simp [adj]

theorem sound (n m : Nat) (c : Nat → Bool)
    (hc : ∀ u v : Nat, u < n → v < n → adj m u v = true → c u ≠ c v) :
    ∀ k u v, u < n → v < n →
      ((OE n m k).1 u v = true → c u ≠ c v) ∧ ((OE n m k).2 u v = true → c u = c v) := by
  intro k
  induction k with
  | zero => intro u v _ _; simp [OE]
  | succ k ih =>
    intro u v hu hv
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact hc u v hu hv h
      · have e1 := (ih u w hu hw).2 h1
        have e2 := hc w v hw hv h2
        rw [e1]; exact e2
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · rw [h]
      · have e1 := (ih u w hu hw).1 h1
        have e2 := hc w v hw hv h2
        revert e1 e2
        cases c u <;> cases c w <;> cases c v <;> simp

theorem mono (n m : Nat) : ∀ k u v,
    ((OE n m k).1 u v = true → (OE n m (k + 1)).1 u v = true) ∧
    ((OE n m k).2 u v = true → (OE n m (k + 1)).2 u v = true) := by
  intro k
  induction k with
  | zero => intro u v; simp [OE]
  | succ k ih =>
    intro u v
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq] at ih ⊢
    constructor
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (ih u w).2 h1, h2⟩
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (ih u w).1 h1, h2⟩

theorem mono_le (n m : Nat) (k : Nat) : ∀ j u v, k ≤ j →
    ((OE n m k).1 u v = true → (OE n m j).1 u v = true) ∧
    ((OE n m k).2 u v = true → (OE n m j).2 u v = true) := by
  intro j
  induction j with
  | zero => intro u v h; rw [show k = 0 by omega]; exact ⟨id, id⟩
  | succ j ih =>
    intro u v h
    rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; exact ⟨id, id⟩
    · have := ih u v (by omega)
      exact ⟨fun x => (mono n m j u v).1 (this.1 x), fun x => (mono n m j u v).2 (this.2 x)⟩

def agree (n m k j : Nat) : Prop :=
  ∀ u v, u < n → v < n → (OE n m k).1 u v = (OE n m j).1 u v ∧ (OE n m k).2 u v = (OE n m j).2 u v

theorem agree_step (n m k j : Nat) (h : agree n m k j) : agree n m (k + 1) (j + 1) := by
  intro u v hu hv
  simp only [OE, newO, newE]
  constructor
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).2 ▸ h1, h2⟩
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).2 ▸ h1, h2⟩
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).1 ▸ h1, h2⟩
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).1 ▸ h1, h2⟩

theorem agree_forever (n m j : Nat) (h : agree n m j (j + 1)) : ∀ i, agree n m j (j + i) := by
  intro i
  induction i with
  | zero => intro u v _ _; exact ⟨rfl, rfl⟩
  | succ i ih =>
    have h2 := agree_step n m j (j + i) ih
    intro u v hu hv
    have a := h u v hu hv
    have b := h2 u v hu hv
    rw [show j + (i + 1) = j + i + 1 by omega]
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩

def cnt (n m k : Nat) : Nat :=
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).1 p.1 p.2 = true)).card +
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).2 p.1 p.2 = true)).card

theorem cnt_le (n m k : Nat) : cnt n m k ≤ 2 * (n * n) := by
  unfold cnt
  have h1 := Finset.card_filter_le (Finset.range n ×ˢ Finset.range n)
    (fun p => (OE n m k).1 p.1 p.2 = true)
  have h2 := Finset.card_filter_le (Finset.range n ×ˢ Finset.range n)
    (fun p => (OE n m k).2 p.1 p.2 = true)
  rw [Finset.card_product, Finset.card_range] at h1 h2
  omega

theorem cnt_lt (n m k : Nat) (h : ¬ agree n m k (k + 1)) : cnt n m k < cnt n m (k + 1) := by
  unfold agree at h
  push Not at h
  obtain ⟨u, v, hu, hv, hne⟩ := h
  have s1 : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).1 p.1 p.2 = true) ⊆
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m (k + 1)).1 p.1 p.2 = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, (mono n m k p.1 p.2).1 b⟩
  have s2 : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).2 p.1 p.2 = true) ⊆
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m (k + 1)).2 p.1 p.2 = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, (mono n m k p.1 p.2).2 b⟩
  have hm : (u, v) ∈ Finset.range n ×ˢ Finset.range n := by simp [hu, hv]
  unfold cnt
  by_cases h1 : (OE n m k).1 u v = (OE n m (k + 1)).1 u v
  · have h2 := hne h1
    have hk : (OE n m k).2 u v = false := by
      cases e : (OE n m k).2 u v
      · rfl
      · exact absurd ((mono n m k u v).2 e) (by rw [← e]; exact Ne.symm h2 ∘ Eq.symm ∘ Eq.symm)
    have hk1 : (OE n m (k + 1)).2 u v = true := by
      cases e : (OE n m (k + 1)).2 u v
      · exact absurd (hk.trans e.symm) h2
      · rfl
    have : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).2 p.1 p.2 = true) ⊂
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m (k + 1)).2 p.1 p.2 = true) := by
      rw [Finset.ssubset_iff_of_subset s2]
      exact ⟨(u, v), by simp [hu, hv, hk1], by simp [hk]⟩
    have := Finset.card_lt_card this
    have := Finset.card_le_card s1
    omega
  · have hk : (OE n m k).1 u v = false := by
      cases e : (OE n m k).1 u v
      · rfl
      · exact absurd (e.trans ((mono n m k u v).1 e).symm) h1
    have hk1 : (OE n m (k + 1)).1 u v = true := by
      cases e : (OE n m (k + 1)).1 u v
      · exact absurd (hk.trans e.symm) h1
      · rfl
    have : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m k).1 p.1 p.2 = true) ⊂
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n m (k + 1)).1 p.1 p.2 = true) := by
      rw [Finset.ssubset_iff_of_subset s1]
      exact ⟨(u, v), by simp [hu, hv, hk1], by simp [hk]⟩
    have := Finset.card_lt_card this
    have := Finset.card_le_card s2
    omega

theorem stab_exists (n m : Nat) : ∀ k, (∃ j, j ≤ k ∧ agree n m j (j + 1)) ∨ k ≤ cnt n m k := by
  intro k
  induction k with
  | zero => right; omega
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · left; exact ⟨j, by omega, h⟩
    · by_cases ha : agree n m k (k + 1)
      · left; exact ⟨k, by omega, ha⟩
      · right; have := cnt_lt n m k ha; omega

theorem stab (n m : Nat) (hn : 1 ≤ n) : ∀ k u v, u < n → v < n →
    (OE n m k).1 u v = true → (OE n m (18 * n ^ 3)).1 u v = true := by
  intro k u v hu hv hk
  have hK : 2 * (n * n) + 1 ≤ 18 * n ^ 3 := by
    have : n * n ≤ n ^ 3 := by
      rw [show n ^ 3 = n * n * n by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
    have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  obtain ⟨j, hj, ha⟩ : ∃ j, j ≤ 2 * (n * n) + 1 ∧ agree n m j (j + 1) := by
    rcases stab_exists n m (2 * (n * n) + 1) with h | h
    · exact h
    · have := cnt_le n m (2 * (n * n) + 1); omega
  have hf := agree_forever n m j ha
  have h1 := (mono_le n m k (max k j) u v (le_max_left _ _)).1 hk
  have e1 := (hf (max k j - j) u v hu hv).1
  rw [show j + (max k j - j) = max k j by omega] at e1
  have e2 := (hf (18 * n ^ 3 - j) u v hu hv).1
  rw [show j + (18 * n ^ 3 - j) = 18 * n ^ 3 by omega] at e2
  rw [← e2, e1]; exact h1

def G (n m : Nat) : SimpleGraph (Fin n) where
  Adj i j := adj m i j = true
  symm := ⟨fun i j h => by simpa [adj_symm] using h⟩
  loopless := ⟨fun i h => by simp [adj_self] at h⟩

theorem walk_lemma (n m : Nat) : ∀ (a b : Fin n) (p : (G n m).Walk a b) (k : Nat), p.length < k →
    (Odd p.length → (OE n m k).1 b a = true) ∧ (Even p.length → (OE n m k).2 b a = true) := by
  intro a b p
  induction p with
  | nil =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    simp [OE, newE]
  | @cons a c b h q ih =>
    intro k hk
    simp only [SimpleGraph.Walk.length_cons] at hk ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hq := ih k (by omega)
    have hadj : adj m c a = true := by
      have : adj m a c = true := h
      rwa [adj_symm] at this
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    constructor
    · intro ho
      have he : Even q.length := by
        rcases Nat.even_or_odd q.length with e | e
        · exact e
        · exact absurd ho (Nat.not_odd_iff_even.mpr (Odd.add_one e))
      exact Or.inr ⟨c, c.isLt, hq.2 he, hadj⟩
    · intro he
      have ho : Odd q.length := by
        rcases Nat.even_or_odd q.length with e | e
        · exact absurd he (Nat.not_even_iff_odd.mpr (Even.add_one e))
        · exact e
      exact Or.inr ⟨c, c.isLt, hq.1 ho, hadj⟩

theorem main (n m : Nat) (hn : 1 ≤ n) :
    answer n 3 m rules = true ↔
      ∃ c : Nat → Bool, ∀ u v : Nat, u < n → v < n → adj m u v = true → c u ≠ c v := by
  rw [answer_iff n m hn]
  constructor
  · intro h
    have hb : (G n m).IsBipartite := by
      rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
      intro v p
      by_contra hne
      have ho : Odd p.length := Nat.not_even_iff_odd.mp hne
      have h1 := (walk_lemma n m v v p (p.length + 1) (by omega)).1 ho
      have h2 := stab n m hn _ v v v.isLt v.isLt h1
      rw [h v v.isLt] at h2
      exact Bool.false_ne_true h2
    obtain ⟨C⟩ := hb
    refine ⟨fun u => if hu : u < n then decide (C ⟨u, hu⟩ = 0) else false, ?_⟩
    intro u v hu hv huv
    have hne : C ⟨u, hu⟩ ≠ C ⟨v, hv⟩ := C.valid (show (G n m).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    simp only [hu, hv, dite_true]
    revert hne
    generalize C ⟨u, hu⟩ = a
    generalize C ⟨v, hv⟩ = b
    revert a b
    decide
  · rintro ⟨c, hc⟩ x hx
    cases e : (OE n m (18 * n ^ 3)).1 x x
    · rfl
    · exact absurd rfl ((sound n m c hc (18 * n ^ 3) x x hx hx).1 e)

end PEqualNP.Outside.L_lib_7441

theorem PEqualNP.Outside.L_lib_7441 : (∀ n m : ℕ, 1 ≤ n →
  (PEqualNP.UniformTemplate.answer n 3 m
      [PEqualNP.UniformTemplate.Rule.E 1 2,
       PEqualNP.UniformTemplate.Rule.eq 1 2,
       PEqualNP.UniformTemplate.Rule.prev 16,
       PEqualNP.UniformTemplate.Rule.prev 11,
       PEqualNP.UniformTemplate.Rule.eq 2 3,
       PEqualNP.UniformTemplate.Rule.and 3 5,
       PEqualNP.UniformTemplate.Rule.ex 2 6,
       PEqualNP.UniformTemplate.Rule.E 3 2,
       PEqualNP.UniformTemplate.Rule.and 7 8,
       PEqualNP.UniformTemplate.Rule.ex 3 9,
       PEqualNP.UniformTemplate.Rule.or 1 10,
       PEqualNP.UniformTemplate.Rule.and 4 5,
       PEqualNP.UniformTemplate.Rule.ex 2 12,
       PEqualNP.UniformTemplate.Rule.and 13 8,
       PEqualNP.UniformTemplate.Rule.ex 3 14,
       PEqualNP.UniformTemplate.Rule.or 2 15,
       PEqualNP.UniformTemplate.Rule.and 11 2,
       PEqualNP.UniformTemplate.Rule.not 17] = true ↔
   ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v)) :=
  fun n m hn => PEqualNP.Outside.L_lib_7441.main n m hn
