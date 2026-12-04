import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Positivity

namespace PEqualNP.Outside.L_lib_2971.Words

open scoped BigOperators

abbrev V (k m : Nat) := Fin k × Fin m
abbrev Word (k m : Nat) := V k m → Fin k

noncomputable def positions {k m : Nat} (w : Word k m) (a : Fin k) : Finset (V k m) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun i => w i = a)

@[simp] theorem mem_positions {k m : Nat} {w : Word k m} {a : Fin k} {i : V k m} :
    i ∈ positions w a ↔ w i = a := by
  unfold positions
  exact (@Finset.mem_filter (V k m) (fun j => w j = a)
    (fun j => Classical.propDecidable (w j = a)) Finset.univ i).trans (by simp)

noncomputable def count {k m : Nat} (w : Word k m) (a : Fin k) : Nat :=
  (positions w a).card

noncomputable def slice (k m : Nat) : Finset (Word k m) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun w : Word k m => ∀ a : Fin k, count w a = m)

noncomputable def hits {k m : Nat} (w b : Word k m) : Nat :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ.filter (fun i : V k m => w i = b i)).card

noncomputable def score {k m : Nat} (u : ℝ) (b : Word k m) : ℝ :=
  ∑ w ∈ slice k m, u ^ hits w b

def replace {k m : Nat} (b : Word k m) (i : V k m) (a : Fin k) : Word k m :=
  fun j => if j = i then a else b j

noncomputable def energy {k m : Nat} (b : Word k m) : Nat :=
  ∑ a : Fin k, (count b a) ^ 2

theorem sum_counts {k m : Nat} (b : Word k m) : (∑ a : Fin k, count b a) = k * m := by
  unfold count positions
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : V k m, (1 : Nat) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (b i)]
      · simp
      · intro a _ ha
        simp [ha.symm]
      · simp
    _ = k * m := by simp [V]

theorem count_fst {k m : Nat} (a : Fin k) : count (Prod.fst : Word k m) a = m := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let e : { i : V k m // i.1 = a } ≃ Fin m :=
    { toFun := fun i => i.val.2
      invFun := fun j => ⟨(a,j), rfl⟩
      left_inv := fun i => Subtype.ext (Prod.ext i.property.symm rfl)
      right_inv := fun _ => rfl }
  unfold count positions
  rw [← Fintype.card_subtype (fun i : V k m => i.1 = a), Fintype.card_congr e]
  simp

theorem position_of_count_pos {k m : Nat} (b : Word k m) (a : Fin k) (h : 0 < count b a) :
    ∃ i : V k m, b i = a := by
  change 0 < (positions b a).card at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  exact ⟨i, mem_positions.mp hi⟩

theorem count_replace_old {k m : Nat} (b : Word k m) (i : V k m) (a : Fin k)
    (hne : a ≠ b i) : count (replace b i a) (b i) + 1 = count b (b i) := by
  classical
  have eq : positions (replace b i a) (b i) = (positions b (b i)).erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [replace, hne]
    · simp [replace, hj]
  unfold count
  rw [eq]
  apply Finset.card_erase_add_one
  simp

theorem count_replace_new {k m : Nat} (b : Word k m) (i : V k m) (a : Fin k)
    (hne : a ≠ b i) : count (replace b i a) a = count b a + 1 := by
  classical
  have eq : positions (replace b i a) a = insert i (positions b a) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [replace]
    · simp [replace, hj]
  unfold count
  rw [eq, Finset.card_insert_of_notMem]
  simp [Ne.symm hne]

theorem count_replace_other {k m : Nat} (b : Word k m) (i : V k m) (a c : Fin k)
    (h₁ : b i ≠ c) (h₂ : a ≠ c) : count (replace b i a) c = count b c := by
  classical
  unfold count
  congr 1
  ext j
  by_cases hj : j = i
  · subst j
    simp [replace, h₁, h₂]
  · simp [replace, hj]

private theorem energy_split {k m : Nat} (b : Word k m) (a c : Fin k) (hc : c ≠ a) :
    energy b = (∑ j ∈ ((Finset.univ : Finset (Fin k)).erase a).erase c, (count b j)^2) +
      (count b c)^2 + (count b a)^2 := by
  classical
  have ha : a ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  have hcm : c ∈ (Finset.univ : Finset (Fin k)).erase a := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩
  unfold energy
  rw [Finset.sum_erase_add _ _ hcm, Finset.sum_erase_add _ _ ha]

theorem energy_replace_lt {k m : Nat} (b : Word k m) (i : V k m) (a : Fin k)
    (move : count b a + 2 ≤ count b (b i)) : energy (replace b i a) < energy b := by
  classical
  have hne : a ≠ b i := by
    intro he
    rw [he] at move
    omega
  have h₁ := count_replace_old b i a hne
  have h₂ := count_replace_new b i a hne
  have hsum : (∑ j ∈ ((Finset.univ : Finset (Fin k)).erase (b i)).erase a, (count (replace b i a) j)^2) =
      (∑ j ∈ ((Finset.univ : Finset (Fin k)).erase (b i)).erase a, (count b j)^2) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hne₂ := (Finset.mem_erase.mp hj).1
    rw [count_replace_other b i a j hne₁.symm hne₂.symm]
  rw [energy_split (replace b i a) (b i) a hne, energy_split b (b i) a hne, hsum, h₂]
  rw [← h₁] at move ⊢
  nlinarith

theorem balanced_of_no_gap {k m : Nat} (b : Word k m)
    (h : ¬ ∃ a c : Fin k, count b c + 2 ≤ count b a) (a : Fin k) : count b a = m := by
  classical
  have hm : (∑ _ : Fin k, m) = k*m := by simp
  rcases Nat.lt_trichotomy (count b a) m with hsmall | eq | hlarge
  · have hle (c : Fin k) : count b c ≤ m := by
      by_contra hc
      apply h
      exact ⟨c, a, by omega⟩
    have hs := Finset.sum_lt_sum (fun c _ => hle c) ⟨a, Finset.mem_univ _, hsmall⟩
    rw [sum_counts b, hm] at hs
    omega
  · exact eq
  · have hle (c : Fin k) : m ≤ count b c := by
      by_contra hc
      apply h
      exact ⟨a, c, by omega⟩
    have hs := Finset.sum_lt_sum (fun c _ => hle c) ⟨a, Finset.mem_univ _, hlarge⟩
    rw [sum_counts b, hm] at hs
    omega

theorem filter_card_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop) :
    letI : ∀ q : Prop, Decidable q := Classical.propDecidable
    ((Finset.univ : Finset α).filter (fun a => p (e a))).card =
      ((Finset.univ : Finset β).filter p).card := by
  classical
  apply Finset.card_bijective e e.bijective
  intro i
  simp

def reindex {k m : Nat} (π : Equiv.Perm (V k m)) (b : Word k m) : Word k m :=
  fun i => b (π i)

def wordPerm {k m : Nat} (π : Equiv.Perm (V k m)) : Equiv.Perm (Word k m) where
  toFun := reindex π
  invFun := reindex π.symm
  left_inv := fun b => funext (fun i => by simp [reindex])
  right_inv := fun b => funext (fun i => by simp [reindex])

theorem count_reindex {k m : Nat} (π : Equiv.Perm (V k m)) (w : Word k m) (a : Fin k) :
    count (reindex π w) a = count w a := by
  exact filter_card_equiv π (fun i => w i = a)

theorem hits_reindex {k m : Nat} (π : Equiv.Perm (V k m)) (w b : Word k m) :
    hits (reindex π w) (reindex π b) = hits w b := by
  exact filter_card_equiv π (fun i => w i = b i)

theorem score_reindex {k m : Nat} (π : Equiv.Perm (V k m)) (u : ℝ) (b : Word k m) :
    score u (reindex π b) = score u b := by
  classical
  unfold score
  symm
  refine Finset.sum_bijective (wordPerm π) (wordPerm π).bijective ?_ ?_
  · intro w
    simp [slice, wordPerm, count_reindex]
  · intro w _
    change u ^ hits w b = u ^ hits (reindex π w) (reindex π b)
    rw [hits_reindex]

theorem score_of_counts_eq {k m : Nat} (u : ℝ) {b c : Word k m}
    (h : ∀ a, count b a = count c a) : score u b = score u c := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let E (a : Fin k) : {i : V k m // b i = a} ≃ {i : V k m // c i = a} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact h a)
  let π := Equiv.ofFiberEquiv E
  have he : reindex π c = b := funext (Equiv.ofFiberEquiv_map E)
  rw [← he, score_reindex]

theorem balance_of_step {k m : Nat} (u : ℝ)
    (step : ∀ (b : Word k m) (i : V k m) (a : Fin k),
      count b a + 2 ≤ count b (b i) → score u b ≤ score u (replace b i a))
    (b : Word k m) : score u b ≤ score u (Prod.fst : Word k m) := by
  classical
  have iteration : ∀ e : Nat, ∀ b : Word k m, energy b = e → score u b ≤ score u (Prod.fst : Word k m) := by
    intro e
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      intro w hw
      by_cases hg : ∃ a c : Fin k, count w c + 2 ≤ count w a
      · obtain ⟨a, c, hac⟩ := hg
        obtain ⟨i, hi⟩ := position_of_count_pos w a (by omega)
        have hmove : count w c + 2 ≤ count w (w i) := by simpa [hi] using hac
        have hdec : energy (replace w i c) < e := by simpa [hw] using energy_replace_lt w i c hmove
        exact (step w i c hmove).trans (ih _ hdec _ rfl)
      · apply le_of_eq
        apply score_of_counts_eq
        intro a
        rw [balanced_of_no_gap w hg a, count_fst]
  exact iteration _ b rfl

theorem desk_of_step (step : ∀ k m : Nat, 2 ≤ k → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    ∀ (b : Word k m) (i : V k m) (a : Fin k),
      count b a + 2 ≤ count b (b i) → score u b ≤ score u (replace b i a)) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ k m : Nat, 2 ≤ k →
      let V := Fin k × Fin m
      let Word := V → Fin k
      let slice := (Finset.univ : Finset Word).filter (fun w =>
        ∀ a : Fin k, (Finset.univ.filter (fun i : V => w i = a)).card = m)
      let hits := fun (w b : Word) => (Finset.univ.filter (fun i : V => w i = b i)).card
      ∀ (u : ℝ), 0 ≤ u → u ≤ 1 → ∀ b : Word,
        (∑ w ∈ slice, u ^ hits w b) ≤ (∑ w ∈ slice, u ^ hits w Prod.fst) := by
  dsimp only
  intro k m hk u hu₀ hu₁ b
  exact balance_of_step u (step k m hk u hu₀ hu₁) b

end PEqualNP.Outside.L_lib_2971.Words


namespace PEqualNP.Outside.L_lib_2971.Coeff

open Finset MvPolynomial
open scoped BigOperators
open PEqualNP.Outside.L_lib_2971.Words

noncomputable def linear {k : ℕ} (u : ℝ) (a : Fin k) : MvPolynomial (Fin k) ℝ :=
  ∑ x : Fin k, C (if x = a then u else 1) * X x

noncomputable def target (k m : ℕ) : Fin k →₀ ℕ :=
  ∑ a : Fin k, Finsupp.single a m

private noncomputable def content {k m : ℕ} (w : Word k m) : Fin k →₀ ℕ :=
  ∑ i : V k m, Finsupp.single (w i) 1

private theorem positions_filter {k m : ℕ} (w : Word k m) (a : Fin k) :
    Words.positions w a = Finset.univ.filter (fun i : V k m => w i = a) := by
  unfold Words.positions
  apply Finset.filter_congr_decidable

private theorem hits_card {k m : ℕ} (w b : Word k m) :
    Words.hits w b = (Finset.univ.filter (fun i : V k m => w i = b i)).card := by
  unfold Words.hits
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

@[simp] theorem target_apply {k m : ℕ} (a : Fin k) : target k m a = m := by
  classical
  simp [target, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem content_apply {k m : ℕ} (w : Word k m) (a : Fin k) :
    content w a = Words.count w a := by
  classical
  simp only [content, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Words.count, positions_filter, Finset.card_filter]

private theorem content_eq_target {k m : ℕ} (w : Word k m) :
    content w = target k m ↔ ∀ a : Fin k, Words.count w a = m := by
  constructor
  · intro h a
    simpa only [content_apply, target_apply] using DFunLike.congr_fun h a
  · intro h
    ext a
    simpa only [content_apply, target_apply] using h a

private theorem word_monomial {k m : ℕ} (u : ℝ) (b w : Word k m) :
    (∏ i : V k m, (C (if w i = b i then u else 1) * X (w i) : MvPolynomial (Fin k) ℝ)) =
      monomial (content w) (u ^ Words.hits w b) := by
  classical
  simp_rw [C_mul_X_eq_monomial]
  have hprod :
      (∏ i : V k m, if w i = b i then u else 1) = u ^ Words.hits w b := by
    rw [← Finset.prod_filter (fun i : V k m => w i = b i) (fun _ => u),
      Finset.prod_const, hits_card]
  rw [← hprod]
  exact AddMonoidAlgebra.prod_single (Finset.univ : Finset (V k m))
    (fun i => Finsupp.single (w i) 1) (fun i => if w i = b i then u else 1)

theorem score_eq_coeff {k m : ℕ} (u : ℝ) (b : Word k m) :
    Words.score u b = (∏ i : V k m, linear u (b i)).coeff (target k m) := by
  classical
  unfold linear
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  simp_rw [word_monomial, MvPolynomial.coeff_monomial, content_eq_target]
  unfold Words.score Words.slice
  rw [Finset.sum_filter]
  apply Finset.sum_congr
  · ext w
    simp
  · intro w _
    by_cases hw : ∀ a : Fin k, Words.count w a = m <;> simp [hw]

theorem prod_linear_eq_counts {k m : ℕ} (u : ℝ) (b : Word k m) :
    (∏ i : V k m, linear u (b i)) = ∏ a : Fin k, linear u a ^ Words.count b a := by
  classical
  simpa only [Finset.prod_const, Words.count, positions_filter] using
    (Finset.prod_fiberwise' (Finset.univ : Finset (V k m)) b (linear u)).symm

theorem score_eq_coeff_counts {k m : ℕ} (u : ℝ) (b : Word k m) :
    Words.score u b = (∏ a : Fin k, linear u a ^ Words.count b a).coeff (target k m) := by
  rw [score_eq_coeff, prod_linear_eq_counts]

end PEqualNP.Outside.L_lib_2971.Coeff


namespace PEqualNP.Outside.L_lib_2971.Algebra

open Finset MvPolynomial
open scoped BigOperators

section Complete

variable {R : Type*} [CommRing R]

def complete (x y : R) : ℕ → R
  | 0 => 1
  | n + 1 => x * complete x y n + y ^ (n + 1)

theorem difference_complete (x y : R) (n : ℕ) :
    (x - y) * complete x y n = x ^ (n + 1) - y ^ (n + 1) := by
  induction n with
  | zero => simp [complete]
  | succ n ih =>
      change (x-y) * (x * complete x y n + y ^ (n+1)) =
        x ^ (n+1+1) - y ^ (n+1+1)
      calc
        _ = x * ((x-y) * complete x y n) + (x-y) * y ^ (n+1) := by ring
        _ = _ := by rw [ih, pow_succ x (n+1), pow_succ y (n+1)]; ring

theorem complete_mul_succ [IsDomain R] {x y : R} (different : x ≠ y) (m n : ℕ) :
    complete x y (m+1) * complete x y (n+1) =
      complete x y (m+n+2) + x*y * (complete x y m * complete x y n) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr different))
  calc
    (x-y)^2 * (complete x y (m+1) * complete x y (n+1)) =
        ((x-y) * complete x y (m+1)) * ((x-y) * complete x y (n+1)) := by ring
    _ = (x^(m+2) - y^(m+2)) * (x^(n+2) - y^(n+2)) := by
        simp only [difference_complete]
    _ = (x-y) * (x^(m+n+2+1)-y^(m+n+2+1)) +
          x*y * ((x^(m+1)-y^(m+1)) * (x^(n+1)-y^(n+1))) := by
        simp only [pow_add, pow_one]
        ring
    _ = _ := by rw [← difference_complete x y (m+n+2),
      ← difference_complete x y m, ← difference_complete x y n]; ring

theorem complete_translate [IsDomain R] {x y v : R} (different : x ≠ y) (hv : v ≠ 0)
    (u : R) (n : ℕ) :
    complete (u + v*x) (u + v*y) n =
      ∑ j ∈ range (n+1), (n+1).choose (j+1) * u^(n-j) * v^j * complete x y j := by
  apply mul_left_cancel₀ (mul_ne_zero hv (sub_ne_zero.mpr different))
  have linear : v * (x-y) = (u+v*x)-(u+v*y) := by ring
  calc
    _ = (u+v*x)^(n+1) - (u+v*y)^(n+1) := by rw [linear, difference_complete]
    _ = (v*x+u)^(n+1) - (v*y+u)^(n+1) := by rw [add_comm u, add_comm u]
    _ = ∑ j ∈ range (n+1), ((n+1).choose (j+1) : R) * u^(n-j) *
          v^(j+1) * (x^(j+1)-y^(j+1)) := by
        rw [add_pow, add_pow, ← sum_sub_distrib, sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, sub_self, add_zero]
        apply sum_congr rfl
        intro j hj
        rw [Nat.add_sub_add_right, mul_pow, mul_pow]
        ring
    _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        rw [← difference_complete x y j, pow_succ]
        ring

end Complete

variable {ι : Type*} [DecidableEq ι]
abbrev Poly (ι : Type*) := MvPolynomial ι ℝ

inductive Peak (a b : ι) : Poly ι → Prop
  | complete (n : ℕ) : Peak a b (Algebra.complete (X a) (X b) n)
  | add {p q : Poly ι} : Peak a b p → Peak a b q → Peak a b (p+q)
  | scale {p : Poly ι} (r : ℝ) : 0 ≤ r → Peak a b p → Peak a b (C r * p)
  | shift {p : Poly ι} (i : ι →₀ ℕ) : i a = i b → Peak a b p →
      Peak a b (monomial i (1 : ℝ) * p)

theorem Peak.one (a b : ι) : Peak a b 1 := Peak.complete 0

theorem Peak.zero (a b : ι) : Peak a b 0 := by
  simpa using Peak.scale 0 (le_refl 0) (Peak.one a b)

theorem Peak.const (a b : ι) {x : ℝ} (nonneg : 0 ≤ x) : Peak a b (C x) := by
  simpa using Peak.scale x nonneg (Peak.one a b)

theorem Peak.variables {a b k : ι} (ka : k ≠ a) (kb : k ≠ b) : Peak a b (X k) := by
  have same : (Finsupp.single k 1 : ι →₀ ℕ) a = Finsupp.single k 1 b := by
    simp [Finsupp.single_eq_of_ne, Ne.symm ka, Ne.symm kb]
  simpa [MvPolynomial.X] using Peak.shift (Finsupp.single k 1) same (Peak.one a b)

theorem Peak.pair (a b : ι) : Peak a b (X a + X b) := by
  simpa [Algebra.complete] using (Peak.complete (a := a) (b := b) 1)

theorem Peak.both {a b : ι} (different : a ≠ b) {p : Poly ι} (h : Peak a b p) :
    Peak a b (X a * X b * p) := by
  have same : (Finsupp.single a 1 + Finsupp.single b 1 : ι →₀ ℕ) a =
      (Finsupp.single a 1 + Finsupp.single b 1 : ι →₀ ℕ) b := by
    simp [Finsupp.single_eq_of_ne, different, Ne.symm different]
  simpa [MvPolynomial.X, ← monomial_mul] using
    Peak.shift (Finsupp.single a 1 + Finsupp.single b 1) same h

theorem Peak.complete_mul {a b : ι} (different : a ≠ b) :
    ∀ m n, Peak a b (Algebra.complete (X a) (X b) m * Algebra.complete (X a) (X b) n)
  | 0, n => by simpa [Algebra.complete] using (Peak.complete (a := a) (b := b) n)
  | m + 1, 0 => by simpa [Algebra.complete] using (Peak.complete (a := a) (b := b) (m+1))
  | m + 1, n + 1 => by
      rw [complete_mul_succ (fun h => different (MvPolynomial.X_injective h))]
      exact Peak.add (Peak.complete _) (Peak.both different (Peak.complete_mul different m n))

theorem Peak.mul_complete {a b : ι} (different : a ≠ b) {p : Poly ι} (h : Peak a b p) (n : ℕ) :
    Peak a b (p * Algebra.complete (X a) (X b) n) := by
  induction h with
  | complete m => exact Peak.complete_mul different m n
  | add hp hq iph iqh => rw [add_mul]; exact Peak.add iph iqh
  | scale r hr hp ih => rw [mul_assoc]; exact Peak.scale r hr ih
  | shift i hi hp ih => rw [mul_assoc]; exact Peak.shift i hi ih

theorem Peak.mul {a b : ι} (different : a ≠ b) {p q : Poly ι} (hp : Peak a b p) (hq : Peak a b q) :
    Peak a b (p*q) := by
  induction hp with
  | complete n => rw [mul_comm]; exact Peak.mul_complete different hq n
  | add hp hq iph iqh => rw [add_mul]; exact Peak.add iph iqh
  | scale r hr hp ih => rw [mul_assoc]; exact Peak.scale r hr ih
  | shift i hi hp ih => rw [mul_assoc]; exact Peak.shift i hi ih

theorem Peak.pow {a b : ι} (different : a ≠ b) {p : Poly ι} (hp : Peak a b p) (n : ℕ) :
    Peak a b (p^n) := by
  induction n with
  | zero => simp [Peak.one]
  | succ n ih => rw [pow_succ]; exact Peak.mul different ih hp

theorem Peak.sum {a b : ι} {J : Type*} (s : Finset J) (p : J → Poly ι)
    (hp : ∀ i ∈ s, Peak a b (p i)) : Peak a b (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Peak.zero a b
  | @insert i s hi ih =>
      rw [sum_insert hi]
      exact Peak.add (hp i (mem_insert_self _ _)) (ih fun j hj => hp j (mem_insert_of_mem hj))

theorem Peak.diagonal_nonpos {a b : ι} (different : a ≠ b) {p : Poly ι} (good : Peak a b p) :
    ∀ e : ι →₀ ℕ, e a = e b → ((X a - X b)^2 * p).coeff e ≤ 0 := by
  induction good with
  | complete n =>
      intro e same
      have no_left : e ≠ Finsupp.single a (n+2) := by
        intro eq
        rw [eq] at same
        simpa [Finsupp.single_eq_of_ne, Ne.symm different] using same
      have no_right : e ≠ Finsupp.single b (n+2) := by
        intro eq
        rw [eq] at same
        simpa [Finsupp.single_eq_of_ne, different] using same
      have expansion :
          (X a - X b)^2 * Algebra.complete (X a) (X b) n =
            (X a)^(n+2) + (X b)^(n+2) -
              ((X a)^(n+1) * X b + X a * (X b)^(n+1) : Poly ι) := by
        rw [pow_two, mul_assoc, difference_complete, pow_succ (X a) (n+1),
          pow_succ (X b) (n+1)]
        ring
      rw [expansion, coeff_sub, MvPolynomial.coeff_add, coeff_X_pow, coeff_X_pow,
        if_neg (Ne.symm no_left), if_neg (Ne.symm no_right), zero_add]
      apply sub_nonpos.mpr
      rw [MvPolynomial.coeff_add, X_pow_eq_monomial, X_pow_eq_monomial]
      simp only [MvPolynomial.X, monomial_mul, mul_one, coeff_monomial]
      exact add_nonneg (by split <;> norm_num) (by split <;> norm_num)
  | add hp hq ip iq =>
      intro e same
      rw [mul_add, MvPolynomial.coeff_add]
      exact add_nonpos (ip e same) (iq e same)
  | @scale q r hr hp ih =>
      intro e same
      rw [show (X a-X b)^2 * (C r * q) = C r * ((X a-X b)^2 * q) by ring, coeff_C_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hr (ih e same)
  | @shift q i hi hp ih =>
      intro e same
      rw [show (X a-X b)^2 * (monomial i (1 : ℝ) * q) =
        monomial i (1 : ℝ) * ((X a-X b)^2 * q) by ring, coeff_monomial_mul']
      split
      · rw [one_mul]
        apply ih
        simp [Finsupp.tsub_apply, same, hi]
      · exact le_refl 0

end PEqualNP.Outside.L_lib_2971.Algebra


namespace PEqualNP.Outside.L_lib_2971.Algebra

open Finset MvPolynomial
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

theorem swap_preserves_exponent {a b : ι} {e : ι →₀ ℕ} (same : e a = e b) :
    e.mapDomain (Equiv.swap a b) = e := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  by_cases ia : i = a
  · subst i
    simpa using same.symm
  by_cases ib : i = b
  · subst i
    simpa using same
  · simp [Equiv.swap_apply_of_ne_of_ne ia ib]

theorem coeff_swap {a b : ι} {e : ι →₀ ℕ} (same : e a = e b) (p : Poly ι) :
    (rename (Equiv.swap a b) p).coeff e = p.coeff e := by
  simpa only [swap_preserves_exponent same] using
    (coeff_rename_mapDomain (Equiv.swap a b) (Equiv.swap a b).injective p e)

theorem Peak.complete_shift {a b : ι} (different : a ≠ b) {u : Poly ι}
    (hu : Peak a b u) {v : ℝ} (hv : 0 < v) (d : ℕ) :
    Peak a b (Algebra.complete (u+C v*X a) (u+C v*X b) d) := by
  have differentX : (X a : Poly ι) ≠ X b := fun h => different (MvPolynomial.X_injective h)
  have hvC : (C v : Poly ι) ≠ 0 := by
    intro h
    exact (ne_of_gt hv) (by simpa using congrArg (fun p : Poly ι => p.coeff 0) h)
  rw [complete_translate differentX hvC]
  apply Peak.sum
  intro j hj
  apply Peak.mul different
  · apply Peak.mul different
    · apply Peak.mul different
      · simpa only [map_natCast] using
          (Peak.const a b (show 0 ≤ ((d+1).choose (j+1) : ℝ) by positivity))
      · exact Peak.pow different hu _
    · simpa only [map_pow] using (Peak.const a b (pow_nonneg hv.le j))
  · exact Peak.complete j

theorem Peak.factor_pair {a b : ι} (different : a ≠ b) {u : Poly ι}
    (hu : Peak a b u) {v : ℝ} (hv : 0 ≤ v) :
    Peak a b ((u+C v*X a)*(u+C v*X b)) := by
  have expansion : (u+C v*X a)*(u+C v*X b) =
      u^2 + C v * (u * (X a+X b)) + C (v*v) * (X a*X b) := by
    rw [map_mul]
    ring
  rw [expansion]
  apply Peak.add
  · exact Peak.add (Peak.pow different hu 2)
      (Peak.scale v hv (Peak.mul different hu (Peak.pair a b)))
  · simpa only [mul_one] using
      (Peak.scale (v*v) (mul_nonneg hv hv) (Peak.both different (Peak.one a b)))

theorem balance_pair {a b : ι} (different : a ≠ b) {u rest : Poly ι}
    (hu : Peak a b u) (hr : Peak a b rest)
    (fixed_u : rename (Equiv.swap a b) u = u)
    (fixed_rest : rename (Equiv.swap a b) rest = rest)
    {v : ℝ} (hv : 0 < v) (m d : ℕ) (e : ι →₀ ℕ) (same : e a = e b) :
    let A := u + C v*X a
    let B := u + C v*X b
    (A^(m+d+2) * B^m * rest).coeff e ≤ (A^(m+d+1) * B^(m+1) * rest).coeff e := by
  dsimp only
  let A : Poly ι := u + C v*X a
  let B : Poly ι := u + C v*X b
  change (A^(m+d+2)*B^m*rest).coeff e ≤ (A^(m+d+1)*B^(m+1)*rest).coeff e
  let I := (A*B)^m*rest
  have goodI : Peak a b I :=
    Peak.mul different (Peak.pow different (Peak.factor_pair different hu hv.le) m) hr
  have goodH : Peak a b (complete A B d) := Peak.complete_shift different hu hv d
  have swappedA : rename (Equiv.swap a b) A = B := by simp [A,B,fixed_u]
  have swappedB : rename (Equiv.swap a b) B = A := by simp [A,B,fixed_u]
  have swappedI : rename (Equiv.swap a b) I = I := by
    simp only [I, map_mul, map_pow, swappedA, swappedB, fixed_rest, mul_comm B A]
  let D := (B-A)*A^(d+1)*I
  have swappedD : rename (Equiv.swap a b) D = (A-B)*B^(d+1)*I := by
    simp only [D, map_mul, map_sub, map_pow, swappedA, swappedB, swappedI]
  have linear : B-A = C v*(X b-X a) := by dsimp [A,B]; ring
  have expansion :
      D + rename (Equiv.swap a b) D =
        C (-(v*v)) * ((X a-X b)^2 * (complete A B d * I)) := by
    rw [swappedD]
    calc
      _ = (B-A)*(A^(d+1)-B^(d+1))*I := by dsimp only [D]; ring
      _ = (B-A)*((A-B)*complete A B d)*I := by rw [difference_complete]
      _ = -((B-A)^2) * (complete A B d * I) := by ring
      _ = _ := by rw [linear, map_neg, map_mul]; ring
  have total := congrArg (fun p : Poly ι => p.coeff e) expansion
  rw [MvPolynomial.coeff_add, coeff_swap same, coeff_C_mul] at total
  have nonneg :
      0 ≤ (-(v*v)) * ((X a-X b)^2 * (complete A B d * I)).coeff e :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (mul_nonneg hv.le hv.le))
      (Peak.diagonal_nonpos different (Peak.mul different goodH goodI) e same)
  have D_nonneg : 0 ≤ D.coeff e := by linarith
  have direct : D = A^(m+d+1)*B^(m+1)*rest - A^(m+d+2)*B^m*rest := by
    simp only [D, I, mul_pow, pow_add, pow_one]
    ring
  rw [direct, coeff_sub] at D_nonneg
  exact sub_nonneg.mp D_nonneg

end PEqualNP.Outside.L_lib_2971.Algebra


namespace PEqualNP.Outside.L_lib_2971.Final

open Finset MvPolynomial
open scoped BigOperators
open PEqualNP.Outside.L_lib_2971.Algebra
open PEqualNP.Outside.L_lib_2971.Words

variable {k m : ℕ}

def other (a c : Fin k) : Finset (Fin k) := (univ.erase a).erase c

theorem mem_other {a c x : Fin k} : x ∈ other a c ↔ x ≠ a ∧ x ≠ c := by
  simp [other, and_comm]

theorem split_sum {R : Type*} [AddCommMonoid R] (f : Fin k → R) {a c : Fin k}
    (different : a ≠ c) :
    (∑ x : Fin k, f x) = f a + f c + ∑ x ∈ other a c, f x := by
  have hc : c ∈ (univ : Finset (Fin k)).erase a := by simp [Ne.symm different]
  calc
    _ = (∑ x ∈ (univ : Finset (Fin k)).erase a, f x) + f a :=
      (sum_erase_add _ f (mem_univ a)).symm
    _ = _ := by
      rw [← sum_erase_add _ f hc]
      simp [other, add_comm, add_left_comm, add_assoc]

theorem split_prod {R : Type*} [CommMonoid R] (f : Fin k → R) {a c : Fin k}
    (different : a ≠ c) :
    (∏ x : Fin k, f x) = f a * f c * ∏ x ∈ other a c, f x := by
  have hc : c ∈ (univ : Finset (Fin k)).erase a := by simp [Ne.symm different]
  calc
    _ = (∏ x ∈ (univ : Finset (Fin k)).erase a, f x) * f a :=
      (prod_erase_mul _ f (mem_univ a)).symm
    _ = _ := by
      rw [← prod_erase_mul _ f hc]
      simp [other, mul_comm, mul_left_comm, mul_assoc]

noncomputable def tail (a c : Fin k) : Poly (Fin k) := ∑ x ∈ other a c, X x

noncomputable def base (u : ℝ) (a c : Fin k) : Poly (Fin k) :=
  C u * (X a + X c) + tail a c

theorem linear_first (u : ℝ) {a c : Fin k} (different : a ≠ c) :
    Coeff.linear u a = base u a c + C (1-u)*X c := by
  have ht : (∑ x ∈ other a c, C (if x = a then u else 1) * (X x : Poly (Fin k))) =
      tail a c := by
    unfold tail
    apply sum_congr rfl
    intro x hx
    simp [(mem_other.mp hx).1]
  unfold Coeff.linear
  rw [split_sum _ different, ht]
  simp [base, map_sub, map_one, Ne.symm different] <;> ring

theorem linear_second (u : ℝ) {a c : Fin k} (different : a ≠ c) :
    Coeff.linear u c = base u a c + C (1-u)*X a := by
  have ht : (∑ x ∈ other a c, C (if x = c then u else 1) * (X x : Poly (Fin k))) =
      tail a c := by
    unfold tail
    apply sum_congr rfl
    intro x hx
    simp [(mem_other.mp hx).2]
  unfold Coeff.linear
  rw [split_sum _ different, ht]
  simp [base, map_sub, map_one, different] <;> ring

theorem base_peak {u : ℝ} (nonneg : 0 ≤ u) (a c : Fin k) : Peak a c (base u a c) := by
  apply Peak.add (Peak.scale _ nonneg (Peak.pair a c))
  apply Peak.sum
  intro x hx
  exact Peak.variables (mem_other.mp hx).1 (mem_other.mp hx).2

theorem base_fixed (u : ℝ) (a c : Fin k) :
    rename (Equiv.swap a c) (base u a c) = base u a c := by
  have ht : rename (Equiv.swap a c) (tail a c) = tail a c := by
    unfold tail
    rw [map_sum]
    apply sum_congr rfl
    intro x hx
    obtain ⟨ha,hc⟩ := mem_other.mp hx
    simp [Equiv.swap_apply_of_ne_of_ne ha hc]
  simp only [base, map_add, map_mul, rename_C, rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right, add_comm (X c : Poly (Fin k)) (X a), ht]

theorem linear_other (u : ℝ) {a c x : Fin k} (different : a ≠ c) (hx : x ∈ other a c) :
    Coeff.linear u x = X a + X c +
      ∑ y ∈ other a c, C (if y = x then u else 1) * X y := by
  obtain ⟨ha,hc⟩ := mem_other.mp hx
  simp only [Coeff.linear, split_sum _ different, if_neg (Ne.symm ha), if_neg (Ne.symm hc),
    C_1, one_mul]

theorem linear_other_peak {u : ℝ} (nonneg : 0 ≤ u) {a c x : Fin k}
    (different : a ≠ c) (hx : x ∈ other a c) : Peak a c (Coeff.linear u x) := by
  rw [linear_other u different hx]
  apply Peak.add (Peak.pair a c)
  apply Peak.sum
  intro y hy
  apply Peak.scale _ (by split <;> simp [nonneg])
  exact Peak.variables (mem_other.mp hy).1 (mem_other.mp hy).2

theorem linear_other_fixed (u : ℝ) {a c x : Fin k}
    (different : a ≠ c) (hx : x ∈ other a c) :
    rename (Equiv.swap a c) (Coeff.linear u x) = Coeff.linear u x := by
  rw [linear_other u different hx]
  simp only [map_add, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm (X c : Poly (Fin k)) (X a)]
  congr 1
  rw [map_sum]
  apply sum_congr rfl
  intro y hy
  obtain ⟨ha,hc⟩ := mem_other.mp hy
  simp [Equiv.swap_apply_of_ne_of_ne ha hc]

theorem local_step (u : ℝ) (nonneg : 0 ≤ u) (atMostOne : u ≤ 1) (mask : Word k m)
    (i : V k m) (a : Fin k) (gap : count mask a + 2 ≤ count mask (mask i)) :
    score u mask ≤ score u (replace mask i a) := by
  classical
  by_cases hu : u = 1
  · subst u
    simp [score]
  let c := mask i
  have different : a ≠ c := by
    intro eq
    change count mask a + 2 ≤ count mask c at gap
    rw [eq] at gap
    omega
  let n := count mask a
  let d := count mask c - n - 2
  have old_c : count mask c = n+d+2 := by
    change count mask a + 2 ≤ count mask c at gap
    dsimp [n,d]
    omega
  have new_c : count (replace mask i a) c = n+d+1 := by
    have h := count_replace_old mask i a different
    change count (replace mask i a) c + 1 = count mask c at h
    omega
  have new_a : count (replace mask i a) a = n+1 := count_replace_new mask i a different
  let rest := ∏ x ∈ other a c, Coeff.linear u x ^ count mask x
  have rest_peak : Peak a c rest := by
    dsimp [rest]
    apply Finset.prod_induction _ (Peak a c)
    · exact fun _ _ hp hq => Peak.mul different hp hq
    · exact Peak.one a c
    · intro x hx
      exact Peak.pow different (linear_other_peak nonneg different hx) _
  have rest_fixed : rename (Equiv.swap a c) rest = rest := by
    dsimp [rest]
    rw [map_prod]
    apply prod_congr rfl
    intro x hx
    rw [map_pow, linear_other_fixed u different hx]
  have rest_after : (∏ x ∈ other a c, Coeff.linear u x ^ count (replace mask i a) x) = rest := by
    apply prod_congr rfl
    intro x hx
    obtain ⟨ha,hc⟩ := mem_other.mp hx
    rw [count_replace_other _ _ _ _ (Ne.symm hc) (Ne.symm ha)]
  have less : 0 < 1-u := sub_pos.mpr (lt_of_le_of_ne atMostOne hu)
  have step := balance_pair different (base_peak nonneg a c) rest_peak
    (base_fixed u a c) rest_fixed less n d (Coeff.target k m) (by simp)
  rw [Coeff.score_eq_coeff_counts, Coeff.score_eq_coeff_counts,
    split_prod _ different, split_prod _ different, rest_after,
    new_a, new_c, old_c, linear_first u different, linear_second u different]
  simpa only [n, mul_comm] using step

end PEqualNP.Outside.L_lib_2971.Final
theorem PEqualNP.Outside.L_lib_2971 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ k m : Nat, 2 ≤ k →
  let V := Fin k × Fin m
  let Word := V → Fin k
  let slice := (Finset.univ : Finset Word).filter (fun w =>
    ∀ a : Fin k, (Finset.univ.filter (fun i : V => w i = a)).card = m)
  let hits := fun (w b : Word) => (Finset.univ.filter (fun i : V => w i = b i)).card
  ∀ (u : ℝ), 0 ≤ u → u ≤ 1 → ∀ b : Word,
    (∑ w ∈ slice, u ^ hits w b) ≤ (∑ w ∈ slice, u ^ hits w Prod.fst) := by
  apply PEqualNP.Outside.L_lib_2971.Words.desk_of_step
  intro k m _ u hu hu1 b i a h
  exact PEqualNP.Outside.L_lib_2971.Final.local_step u hu hu1 b i a h
