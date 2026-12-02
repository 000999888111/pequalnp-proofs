import Mathlib
import PEqualNP.Defs
open MvPolynomial
namespace PEqualNP.Outside.L_lib_7396
theorem exactTriple {R : Type} [CommRing R] {n : ℕ} (u v w : Fin n) (a : R) :
  (C a * (X u * X v * X w) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) = a := by
  rw [coeff_C_mul, coeff_mul_X, coeff_mul_X]
  simp [X, coeff_monomial]
theorem arbitraryTriple {R : Type} [CommRing R] {n : ℕ} (u v w i j k : Fin n) (a : R) :
  (C a * (X i * X j * X k) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) =
  if Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 =
    Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 then a else 0 := by
  simp [X, monomial_mul, coeff_monomial]
theorem squareZero {R : Type} [CommRing R] {n : ℕ} (u v w i j : Fin n) (a : R)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
  (C a * (X i ^ 2 * X j) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) = 0 := by
  simp only [pow_two, X, mul_assoc, ← monomial_mul_monomial, one_mul, coeff_C_mul, coeff_monomial]
  have hne : Finsupp.single i 1 + Finsupp.single i 1 + Finsupp.single j 1 ≠
      Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 := by
    intro h
    have hi := congrArg (fun f : Fin n →₀ ℕ => f i) h
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hi
    split_ifs at hi <;> simp_all <;> omega
  simp [← add_assoc, hne]
theorem edgeTerm {R : Type} [CommRing R] {n : ℕ} (u v w i j k : Fin n) (a : R)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
  ((C a * X k) * (X i ^ 2 + X i * X j + X j ^ 2) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) =
  if Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 =
    Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 then a else 0 := by
  rw [mul_add, mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have h1 : (C a * X k) * X i ^ 2 = (C a * (X i ^ 2 * X k) : MvPolynomial (Fin n) R) := by ring
  have h2 : (C a * X k) * (X i * X j) = (C a * (X i * X j * X k) : MvPolynomial (Fin n) R) := by ring
  have h3 : (C a * X k) * X j ^ 2 = (C a * (X j ^ 2 * X k) : MvPolynomial (Fin n) R) := by ring
  rw [h1, h2, h3, squareZero u v w i k a huv huw hvw,
    arbitraryTriple u v w i j k a, squareZero u v w j k a huv huw hvw]
  simp
theorem quadraticZero {R : Type} [CommRing R] {n : ℕ} (u v w i j : Fin n) (a : R) :
  (C a * (X i * X j) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) = 0 := by
  have hne : Finsupp.single i 1 + Finsupp.single j 1 ≠
      Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 := by
    intro h
    have hs := congrArg (fun f : Fin n →₀ ℕ => f.sum (fun _ x => x)) h
    simp [Finsupp.sum_fintype, Finset.sum_add_distrib] at hs
  simp [X, coeff_monomial, hne]
theorem quadraticEdgeZero {R : Type} [CommRing R] {n : ℕ} (u v w i j : Fin n) (a : R) :
  (C a * (X i ^ 2 + X i * X j + X j ^ 2) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) = 0 := by
  rw [mul_add, mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  simp only [pow_two, quadraticZero]
  simp

theorem edgeFull {R : Type} [CommRing R] {n : ℕ} (u v w i j : Fin n) (a : R) (d : Fin n → R)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
  ((C a + ∑ k : Fin n, C (d k) * X k) * (X i ^ 2 + X i * X j + X j ^ 2) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) =
  ∑ k : Fin n, if Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 =
    Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 then d k else 0 := by
  rw [add_mul, MvPolynomial.coeff_add, quadraticEdgeZero]
  simp only [zero_add, Finset.sum_mul, coeff_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact edgeTerm u v w i j k (d k) huv huw hvw
theorem linearZero {R : Type} [CommRing R] {n : ℕ} (u v w i : Fin n) (a : R) :
  (C a * X i : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) = 0 := by
  have hne : Finsupp.single i 1 ≠
      Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 := by
    intro h
    have hs := congrArg (fun f : Fin n →₀ ℕ => f.sum (fun _ x => x)) h
    simp [Finsupp.sum_fintype, Finset.sum_add_distrib] at hs
  simp [X, coeff_monomial, hne]

theorem constantZero {R : Type} [CommRing R] {n : ℕ} (u v w : Fin n) (a : R) :
  (C a : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) = 0 := by
  have hne : (0 : Fin n →₀ ℕ) ≠
      Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 := by
    intro h
    have hs := congrArg (fun f : Fin n →₀ ℕ => f.sum (fun _ x => x)) h
    simp [Finsupp.sum_fintype, Finset.sum_add_distrib] at hs
  simp [coeff_C, hne]

theorem qF1Zero {R : Type} [CommRing R] {n : ℕ} (u v w i : Fin n) (a : R)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
  (C a * (X i ^ 3 - 1) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) = 0 := by
  rw [mul_sub, MvPolynomial.coeff_sub]
  have h : (C a * X i ^ 3 : MvPolynomial (Fin n) R) = C a * (X i ^ 2 * X i) := by ring
  rw [h, squareZero u v w i i a huv huw hvw]
  rw [mul_one, constantZero]
  simp

theorem qF2Zero {R : Type} [CommRing R] {n : ℕ} (u v w i : Fin n) (a : R)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
  (C a * (X i ^ 3 - X i) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) = 0 := by
  rw [mul_sub, MvPolynomial.coeff_sub]
  have h : (C a * X i ^ 3 : MvPolynomial (Fin n) R) = C a * (X i ^ 2 * X i) := by ring
  rw [h, squareZero u v w i i a huv huw hvw, linearZero]
  simp

lemma edge_triple_unique {n : Nat} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ a b, adj a b = adj b a)
    (u v w i j t : Fin n)
    (huv : u.val < v.val) (hij : i.val < j.val)
    (huw : u ≠ w) (hvw : v ≠ w)
    (huw0 : adj u w = false) (hvw0 : adj v w = false)
    (hij1 : adj i j = true)
    (he : Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single t 1 =
      Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) :
    i = u ∧ j = v ∧ t = w := by
  have hi : i = u ∨ i = v ∨ i = w := by
    by_contra hn
    have h := congrArg (fun x : Fin n →₀ Nat => x i) he
    simp only [not_or] at hn
    simp [Finsupp.add_apply, Finsupp.single_apply, hn.1, hn.2.1, hn.2.2] at h
  have hj : j = u ∨ j = v ∨ j = w := by
    by_contra hn
    have h := congrArg (fun x : Fin n →₀ Nat => x j) he
    simp only [not_or] at hn
    simp [Finsupp.add_apply, Finsupp.single_apply, hn.1, hn.2.1, hn.2.2] at h
  have hed : i = u ∧ j = v := by
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
      subst i <;> subst j <;> simp_all <;> try omega
    all_goals first | exact False.elim (by simpa [hsym] using hij1) | omega
  obtain ⟨rfl, rfl⟩ := hed
  refine ⟨rfl, rfl, ?_⟩
  by_contra hn
  have h := congrArg (fun x : Fin n →₀ Nat => x w) he
  simp [Finsupp.add_apply, Finsupp.single_apply, huw, hvw, hn] at h

lemma squarefree_edge_sum {R : Type} [CommRing R] {n : Nat}
    (adj : Fin n → Fin n → Bool) (d : Fin n → Fin n → Fin n → R)
    (hsym : ∀ a b, adj a b = adj b a)
    (u v w : Fin n) (huv : u.val < v.val) (huv1 : adj u v = true)
    (huw : u ≠ w) (hvw : v ≠ w)
    (huw0 : adj u w = false) (hvw0 : adj v w = false) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
      if i.val < j.val ∧ adj i j = true then
        if Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single t 1 =
          Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 then d i j t else 0
      else 0) = d u v w := by
  classical
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
        if i = u ∧ j = v ∧ t = w then d u v w else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro t ht
      by_cases good : i.val < j.val ∧ adj i j = true
      · by_cases he : Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single t 1 =
            Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1
        · obtain ⟨rfl, rfl, rfl⟩ := edge_triple_unique adj hsym u v w i j t huv good.1 huw hvw huw0 hvw0 good.2 he
          simp [huv, huv1]
        · have neq : ¬ (i = u ∧ j = v ∧ t = w) := by
            rintro ⟨rfl, rfl, rfl⟩
            exact he rfl
          simp [good, he, neq]
      · have neq : ¬ (i = u ∧ j = v ∧ t = w) := by
          rintro ⟨rfl, rfl, rfl⟩
          exact good ⟨huv, huv1⟩
        have ngood : ¬ (i < j ∧ adj i j = true) := by simpa using good
        simp [ngood, neq]
    _ = d u v w := by
      simp only [ite_and]
      simp
theorem edgeFullF2 {R : Type} [CommRing R] {n : ℕ} (u v w i j : Fin n) (a : R) (d : Fin n → R)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
  ((C a + ∑ k : Fin n, C (d k) * X k) * (X i ^ 2 + X i * X j + X j ^ 2 - 1) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) =
  ∑ k : Fin n, if Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 =
    Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 then d k else 0 := by
  rw [mul_sub, mul_one, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, constantZero, coeff_sum]
  simp only [linearZero, Finset.sum_const_zero, add_zero, sub_zero]
  exact edgeFull u v w i j a d huv huw hvw
theorem firstCaseF1 {R : Type} [CommRing R] {n : ℕ}
    (adj : Fin n → Fin n → Bool) (c : Fin n → Fin n → R)
    (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R)
    (hsym : ∀ a b, adj a b = adj b a)
    (u v w : Fin n) (huv : u.val < v.val) (huv1 : adj u v = true)
    (huw : u ≠ w) (hvw : v ≠ w)
    (huw0 : adj u w = false) (hvw0 : adj v w = false)
    (heq : (∑ i : Fin n, ∑ j : Fin n,
      if i.val < j.val ∧ adj i j = true then
        (C (c i j) + ∑ k : Fin n, C (d i j k) * X k) *
          (X i ^ 2 + X i * X j + X j ^ 2)
      else (0 : MvPolynomial (Fin n) R)) +
      (∑ i : Fin n, C (q i) * (X i ^ 3 - 1)) = C lam) : d u v w = 0 := by
  have huvne : u ≠ v := by intro h; subst v; exact (Nat.lt_irrefl _) huv
  let m := Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1
  have he := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff m) heq
  rw [MvPolynomial.coeff_add] at he
  simp only [coeff_sum] at he
  have qzero : (∑ i : Fin n, (C (q i) * (X i ^ 3 - 1) : MvPolynomial (Fin n) R).coeff m) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact qF1Zero u v w i (q i) huvne huw hvw
  rw [qzero, add_zero, constantZero] at he
  have hedges : (∑ i : Fin n, ∑ j : Fin n,
      (if i.val < j.val ∧ adj i j = true then
        (C (c i j) + ∑ k : Fin n, C (d i j k) * X k) *
          (X i ^ 2 + X i * X j + X j ^ 2)
       else (0 : MvPolynomial (Fin n) R)).coeff m) = d u v w := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i.val < j.val ∧ adj i j = true then
          if Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 =
            Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 then d i j k else 0
        else 0 := by
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro j hj
        by_cases h : i.val < j.val ∧ adj i j = true
        · rw [if_pos h]
          simp only [if_pos h]
          exact edgeFull u v w i j (c i j) (d i j) huvne huw hvw
        · have hg : ¬ (i < j ∧ adj i j = true) := by simpa using h
          rw [if_neg h]
          simp [hg]
      _ = d u v w := squarefree_edge_sum adj d hsym u v w huv huv1 huw hvw huw0 hvw0
  exact hedges.symm.trans he

theorem firstCaseF2 {R : Type} [CommRing R] {n : ℕ}
    (adj : Fin n → Fin n → Bool) (c : Fin n → Fin n → R)
    (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R)
    (hsym : ∀ a b, adj a b = adj b a)
    (u v w : Fin n) (huv : u.val < v.val) (huv1 : adj u v = true)
    (huw : u ≠ w) (hvw : v ≠ w)
    (huw0 : adj u w = false) (hvw0 : adj v w = false)
    (heq : (∑ i : Fin n, ∑ j : Fin n,
      if i.val < j.val ∧ adj i j = true then
        (C (c i j) + ∑ k : Fin n, C (d i j k) * X k) *
          (X i ^ 2 + X i * X j + X j ^ 2 - 1)
      else (0 : MvPolynomial (Fin n) R)) +
      (∑ i : Fin n, C (q i) * (X i ^ 3 - X i)) = C lam) : d u v w = 0 := by
  have huvne : u ≠ v := by intro h; subst v; exact (Nat.lt_irrefl _) huv
  let m := Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1
  have he := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff m) heq
  rw [MvPolynomial.coeff_add] at he
  simp only [coeff_sum] at he
  have qzero : (∑ i : Fin n, (C (q i) * (X i ^ 3 - X i) : MvPolynomial (Fin n) R).coeff m) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact qF2Zero u v w i (q i) huvne huw hvw
  rw [qzero, add_zero, constantZero] at he
  have hedges : (∑ i : Fin n, ∑ j : Fin n,
      (if i.val < j.val ∧ adj i j = true then
        (C (c i j) + ∑ k : Fin n, C (d i j k) * X k) *
          (X i ^ 2 + X i * X j + X j ^ 2 - 1)
       else (0 : MvPolynomial (Fin n) R)).coeff m) = d u v w := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i.val < j.val ∧ adj i j = true then
          if Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 =
            Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 then d i j k else 0
        else 0 := by
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro j hj
        by_cases h : i.val < j.val ∧ adj i j = true
        · rw [if_pos h]
          simp only [if_pos h]
          exact edgeFullF2 u v w i j (c i j) (d i j) huvne huw hvw
        · have hg : ¬ (i < j ∧ adj i j = true) := by simpa using h
          rw [if_neg h]
          simp [hg]
      _ = d u v w := squarefree_edge_sum adj d hsym u v w huv huv1 huw hvw huw0 hvw0
  exact hedges.symm.trans he

end PEqualNP.Outside.L_lib_7396

namespace PEqualNP.Outside.L_lib_7396

lemma eq_mixed_double {n : ℕ} (u w i j k : Fin n) (huw : u ≠ w) (hij : i ≠ j) :
    Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 =
      (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1 : Fin n →₀ ℕ) ↔
    (i = u ∧ j = w ∧ k = u) ∨ (i = w ∧ j = u ∧ k = u) := by
  constructor
  · intro h
    have hu := congrArg (fun f : Fin n →₀ ℕ => f u) h
    have hw := congrArg (fun f : Fin n →₀ ℕ => f w) h
    have hor : i = u ∨ j = u := by
      by_contra hn
      simp only [not_or] at hn
      simp [Finsupp.add_apply, Finsupp.single_apply, hn.1, hn.2, huw] at hu
      split_ifs at hu <;> omega
    rcases hor with hi | hj
    · subst i
      have hju : j ≠ u := by exact Ne.symm hij
      have hk : k = u := by
        simp [Finsupp.add_apply, Finsupp.single_apply, hju, huw] at hu
        split_ifs at hu <;> simp_all
      subst k
      have hjw : j = w := by
        simp [Finsupp.add_apply, Finsupp.single_apply, huw] at hw
        exact hw
      exact Or.inl ⟨rfl, hjw, rfl⟩
    · subst j
      have hiu : i ≠ u := hij
      have hk : k = u := by
        simp [Finsupp.add_apply, Finsupp.single_apply, hiu, huw] at hu
        split_ifs at hu <;> simp_all
      subst k
      have hiw : i = w := by
        simp [Finsupp.add_apply, Finsupp.single_apply, huw] at hw
        exact hw
      exact Or.inr ⟨hiw, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> ext x <;>
      simp [Finsupp.add_apply, Finsupp.single_apply] <;> omega

end PEqualNP.Outside.L_lib_7396

namespace PEqualNP.Outside.L_lib_7396

lemma eq_double_single {n : ℕ} (u w i j : Fin n) (huw : u ≠ w) :
    Finsupp.single i 1 + Finsupp.single i 1 + Finsupp.single j 1 =
      (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1 : Fin n →₀ ℕ) ↔
    i = u ∧ j = w := by
  constructor
  · intro h
    have hi := congrArg (fun f : Fin n →₀ ℕ => f i) h
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hi
    have hiu : i = u := by
      by_contra hne
      simp only [hne, Ne.symm hne, if_false, if_true] at hi
      split_ifs at hi <;> omega
    subst i
    have hw := congrArg (fun f : Fin n →₀ ℕ => f w) h
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hw
    simp only [huw, Ne.symm huw, if_false, if_true, zero_add] at hw
    have hjw : j = w := by
      split_ifs at hw <;> simp_all
    exact ⟨rfl, hjw⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end PEqualNP.Outside.L_lib_7396

namespace PEqualNP.Outside.L_lib_7396

lemma coeff_square_triple {R : Type} [CommRing R] {n : ℕ}
    (u w i j : Fin n) (a : R) (huw : u ≠ w) :
  (MvPolynomial.C a * (MvPolynomial.X i ^ 2 * MvPolynomial.X j) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) =
  if i = u ∧ j = w then a else 0 := by
  simp only [pow_two, MvPolynomial.X, MvPolynomial.monomial_mul,
    one_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  simp only [eq_double_single u w i j huw]
  split_ifs <;> simp_all

end PEqualNP.Outside.L_lib_7396


namespace PEqualNP.Outside.L_lib_7396

lemma coeff_mixed_triple {R : Type} [CommRing R] {n : ℕ}
    (u w i j k : Fin n) (a : R) (huw : u ≠ w) (hij : i ≠ j) :
  (C a * (X i * X j * X k) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) =
  if (i = u ∧ j = w ∧ k = u) ∨ (i = w ∧ j = u ∧ k = u) then a else 0 := by
  simp [X, monomial_mul, coeff_monomial, eq_mixed_double u w i j k huw hij]

lemma coeff_double_edge {R : Type} [CommRing R] {n : ℕ}
    (u w i j k : Fin n) (a : R) (huw : u ≠ w) (hij : i ≠ j) :
  ((C a * X k) * (X i ^ 2 + X i * X j + X j ^ 2) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) =
  (if i = u ∧ k = w then a else 0) +
  (if (i = u ∧ j = w ∧ k = u) ∨ (i = w ∧ j = u ∧ k = u) then a else 0) +
  (if j = u ∧ k = w then a else 0) := by
  rw [mul_add, mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have h1 : (C a * X k) * X i ^ 2 = (C a * (X i ^ 2 * X k) : MvPolynomial (Fin n) R) := by ring
  have h2 : (C a * X k) * (X i * X j) = (C a * (X i * X j * X k) : MvPolynomial (Fin n) R) := by ring
  have h3 : (C a * X k) * X j ^ 2 = (C a * (X j ^ 2 * X k) : MvPolynomial (Fin n) R) := by ring
  rw [h1, h2, h3, coeff_square_triple u w i k a huw,
    coeff_mixed_triple u w i j k a huw hij, coeff_square_triple u w j k a huw]

end PEqualNP.Outside.L_lib_7396

namespace PEqualNP.Outside.L_lib_7396

lemma coeff_double_edge_nonadj {R : Type} [CommRing R] {n : ℕ}
    (adj : Fin n → Fin n → Bool) (hsym : ∀ a b, adj a b = adj b a)
    (u w i j k : Fin n) (a : R) (huw : u ≠ w) (hij : i ≠ j)
    (huw0 : adj u w = false) (hij1 : adj i j = true) :
  ((C a * X k) * (X i ^ 2 + X i * X j + X j ^ 2) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) =
  (if i = u ∧ k = w then a else 0) + (if j = u ∧ k = w then a else 0) := by
  have hn : ¬ ((i = u ∧ j = w ∧ k = u) ∨ (i = w ∧ j = u ∧ k = u)) := by
    rintro (⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩)
    · simp [huw0] at hij1
    · rw [hsym] at hij1
      simp [huw0] at hij1
  rw [coeff_double_edge u w i j k a huw hij]
  simp [hn]

lemma coeff_double_full {R : Type} [CommRing R] {n : ℕ}
    (adj : Fin n → Fin n → Bool) (hsym : ∀ a b, adj a b = adj b a)
    (u w i j : Fin n) (a : R) (d : Fin n → R) (huw : u ≠ w) (hij : i ≠ j)
    (huw0 : adj u w = false) (hij1 : adj i j = true)
    (hz : (C a * (X i ^ 2 + X i * X j + X j ^ 2) : MvPolynomial (Fin n) R).coeff
      (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) = 0) :
  ((C a + ∑ k : Fin n, C (d k) * X k) * (X i ^ 2 + X i * X j + X j ^ 2) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) =
  (if i = u then d w else 0) + (if j = u then d w else 0) := by
  rw [add_mul, MvPolynomial.coeff_add, hz]
  simp only [zero_add, Finset.sum_mul, coeff_sum]
  have he : ∀ k : Fin n,
      ((C (d k) * X k) * (X i ^ 2 + X i * X j + X j ^ 2) : MvPolynomial (Fin n) R).coeff
      (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) =
      (if i = u ∧ k = w then d k else 0) + (if j = u ∧ k = w then d k else 0) :=
    fun k => coeff_double_edge_nonadj adj hsym u w i j k (d k) huw hij huw0 hij1
  simp only [he, Finset.sum_add_distrib, ite_and]
  simp

end PEqualNP.Outside.L_lib_7396

namespace PEqualNP.Outside.L_lib_7396

lemma coeff_double_quadratic_zero {R : Type} [CommRing R] {n : ℕ}
    (u w i j : Fin n) (a : R) :
  (C a * (X i * X j) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) = 0 := by
  have hne : Finsupp.single i 1 + Finsupp.single j 1 ≠
      Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1 := by
    intro h
    have hs := congrArg (fun f : Fin n →₀ ℕ => f.sum (fun _ x => x)) h
    simp [Finsupp.sum_fintype, Finset.sum_add_distrib] at hs
  simp [X, coeff_monomial, hne]

lemma coeff_double_quadratic_edge_zero {R : Type} [CommRing R] {n : ℕ}
    (u w i j : Fin n) (a : R) :
  (C a * (X i ^ 2 + X i * X j + X j ^ 2) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) = 0 := by
  rw [mul_add, mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  simp only [pow_two, coeff_double_quadratic_zero]
  simp

lemma coeff_double_cubic_pure_zero {R : Type} [CommRing R] {n : ℕ}
    (u w i : Fin n) (a : R) (huw : u ≠ w) :
  (C a * X i ^ 3 : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) = 0 := by
  have h : (C a * X i ^ 3 : MvPolynomial (Fin n) R) = C a * (X i ^ 2 * X i) := by ring
  rw [h, coeff_square_triple u w i i a huw]
  have hn : ¬ (i = u ∧ i = w) := by rintro ⟨rfl, rfl⟩; exact huw rfl
  simp [hn]

end PEqualNP.Outside.L_lib_7396

namespace PEqualNP.Outside.L_lib_7396

lemma coeff_double_linear_zero {R : Type} [CommRing R] {n : ℕ}
    (u w i : Fin n) (a : R) :
  (C a * X i : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) = 0 := by
  have hne : Finsupp.single i 1 ≠
      Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1 := by
    intro h
    have hs := congrArg (fun f : Fin n →₀ ℕ => f.sum (fun _ x => x)) h
    simp [Finsupp.sum_fintype, Finset.sum_add_distrib] at hs
  simp [X, coeff_monomial, hne]

lemma coeff_double_constant_zero {R : Type} [CommRing R] {n : ℕ}
    (u w : Fin n) (a : R) :
  (C a : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) = 0 := by
  have hne : (0 : Fin n →₀ ℕ) ≠
      Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1 := by
    intro h
    have hs := congrArg (fun f : Fin n →₀ ℕ => f.sum (fun _ x => x)) h
    simp [Finsupp.sum_fintype, Finset.sum_add_distrib] at hs
  simp [coeff_C, hne]

lemma coeff_double_qF1_zero {R : Type} [CommRing R] {n : ℕ}
    (u w i : Fin n) (a : R) (huw : u ≠ w) :
  (C a * (X i ^ 3 - 1) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) = 0 := by
  rw [mul_sub, MvPolynomial.coeff_sub, mul_one,
    coeff_double_cubic_pure_zero u w i a huw, coeff_double_constant_zero]
  simp

lemma coeff_double_qF2_zero {R : Type} [CommRing R] {n : ℕ}
    (u w i : Fin n) (a : R) (huw : u ≠ w) :
  (C a * (X i ^ 3 - X i) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) = 0 := by
  rw [mul_sub, MvPolynomial.coeff_sub,
    coeff_double_cubic_pure_zero u w i a huw, coeff_double_linear_zero]
  simp

end PEqualNP.Outside.L_lib_7396

namespace PEqualNP.Outside.L_lib_7396

lemma coeff_double_fullF2 {R : Type} [CommRing R] {n : ℕ}
    (adj : Fin n → Fin n → Bool) (hsym : ∀ a b, adj a b = adj b a)
    (u w i j : Fin n) (a : R) (d : Fin n → R) (huw : u ≠ w) (hij : i ≠ j)
    (huw0 : adj u w = false) (hij1 : adj i j = true) :
  ((C a + ∑ k : Fin n, C (d k) * X k) * (X i ^ 2 + X i * X j + X j ^ 2 - 1) : MvPolynomial (Fin n) R).coeff
    (Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1) =
  (if i = u then d w else 0) + (if j = u then d w else 0) := by
  rw [mul_sub, mul_one, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
    coeff_double_constant_zero, coeff_sum]
  simp only [coeff_double_linear_zero, Finset.sum_const_zero, add_zero, sub_zero]
  exact coeff_double_full adj hsym u w i j a d huw hij huw0 hij1
    (coeff_double_quadratic_edge_zero u w i j a)

end PEqualNP.Outside.L_lib_7396

namespace PEqualNP.Outside.L_lib_7396

lemma ordered_edge_sum {R : Type} [AddCommMonoid R] {n : ℕ}
  (adj : Fin n → Fin n → Bool) (hsym : ∀ a b, adj a b = adj b a)
  (hloop : ∀ a, adj a a = false) (p w : Fin n) (d : Fin n → Fin n → Fin n → R) :
  (∑ i : Fin n, ∑ j : Fin n,
    if i.val < j.val ∧ adj i j = true then
      (if i = p then d i j w else 0) + (if j = p then d i j w else 0)
    else 0) = ∑ t : Fin n, if adj p t = true then
      (if p.val < t.val then d p t w else d t p w) else 0 := by
  classical
  calc
    _ = (∑ i : Fin n, ∑ j : Fin n, if i = p then
            (if i.val < j.val ∧ adj i j = true then d i j w else 0) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j = p then
            (if i.val < j.val ∧ adj i j = true then d i j w else 0) else 0) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> simp_all
    _ = (∑ j : Fin n, if p.val < j.val ∧ adj p j = true then d p j w else 0) +
        (∑ i : Fin n, if i.val < p.val ∧ adj i p = true then d i p w else 0) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp
    _ = ∑ t : Fin n, if adj p t = true then
      (if p.val < t.val then d p t w else d t p w) else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t ht
      by_cases he : t = p
      · subst t; simp [hloop]
      · have hlt : p.val < t.val ∨ t.val < p.val := by
          have hv : p.val ≠ t.val := by intro h; apply he; exact Fin.ext h.symm
          omega
        rcases hlt with hlt | hlt
        · have hn : ¬ t.val < p.val := by omega
          simp [hlt, hn, hsym p t]
        · have hn : ¬ p.val < t.val := by omega
          simp [hlt, hn, hsym p t]

end PEqualNP.Outside.L_lib_7396

namespace PEqualNP.Outside.L_lib_7396

lemma squareCaseF1 {R : Type} [CommRing R] {n : ℕ}
    (adj : Fin n → Fin n → Bool) (c : Fin n → Fin n → R)
    (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R)
    (hsym : ∀ a b, adj a b = adj b a) (hloop : ∀ a, adj a a = false)
    (u w : Fin n) (huw : u ≠ w) (huw0 : adj u w = false)
    (heq : (∑ i : Fin n, ∑ j : Fin n,
      if i.val < j.val ∧ adj i j = true then
        (C (c i j) + ∑ k : Fin n, C (d i j k) * X k) *
          (X i ^ 2 + X i * X j + X j ^ 2)
      else (0 : MvPolynomial (Fin n) R)) +
      (∑ i : Fin n, C (q i) * (X i ^ 3 - 1)) = C lam) :
    (∑ t : Fin n, if adj u t = true then
      (if u.val < t.val then d u t w else d t u w) else 0) = 0 := by
  let m := Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1
  have he := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff m) heq
  rw [MvPolynomial.coeff_add] at he
  simp only [coeff_sum] at he
  have qzero : (∑ i : Fin n, (C (q i) * (X i ^ 3 - 1) : MvPolynomial (Fin n) R).coeff m) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact coeff_double_qF1_zero u w i (q i) huw
  rw [qzero, add_zero, coeff_double_constant_zero] at he
  have hedges : (∑ i : Fin n, ∑ j : Fin n,
      (if i.val < j.val ∧ adj i j = true then
        (C (c i j) + ∑ k : Fin n, C (d i j k) * X k) *
          (X i ^ 2 + X i * X j + X j ^ 2)
       else (0 : MvPolynomial (Fin n) R)).coeff m) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i.val < j.val ∧ adj i j = true then
          (if i = u then d i j w else 0) + (if j = u then d i j w else 0) else 0 := by
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    by_cases h : i.val < j.val ∧ adj i j = true
    · rw [if_pos h]
      simp only [if_pos h]
      have hij : i ≠ j := by intro hh; subst j; exact (Nat.lt_irrefl _) h.1
      exact coeff_double_full adj hsym u w i j (c i j) (d i j) huw hij huw0 h.2
        (coeff_double_quadratic_edge_zero u w i j (c i j))
    · have hg : ¬ (i < j ∧ adj i j = true) := by simpa using h
      rw [if_neg h]
      simp [hg]
  rw [hedges, ordered_edge_sum adj hsym hloop u w d] at he
  exact he


lemma squareCaseF2 {R : Type} [CommRing R] {n : ℕ}
    (adj : Fin n → Fin n → Bool) (c : Fin n → Fin n → R)
    (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R)
    (hsym : ∀ a b, adj a b = adj b a) (hloop : ∀ a, adj a a = false)
    (u w : Fin n) (huw : u ≠ w) (huw0 : adj u w = false)
    (heq : (∑ i : Fin n, ∑ j : Fin n,
      if i.val < j.val ∧ adj i j = true then
        (C (c i j) + ∑ k : Fin n, C (d i j k) * X k) *
          (X i ^ 2 + X i * X j + X j ^ 2 - 1)
      else (0 : MvPolynomial (Fin n) R)) +
      (∑ i : Fin n, C (q i) * (X i ^ 3 - X i)) = C lam) :
    (∑ t : Fin n, if adj u t = true then
      (if u.val < t.val then d u t w else d t u w) else 0) = 0 := by
  let m := Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single w 1
  have he := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff m) heq
  rw [MvPolynomial.coeff_add] at he
  simp only [coeff_sum] at he
  have qzero : (∑ i : Fin n, (C (q i) * (X i ^ 3 - X i) : MvPolynomial (Fin n) R).coeff m) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact coeff_double_qF2_zero u w i (q i) huw
  rw [qzero, add_zero, coeff_double_constant_zero] at he
  have hedges : (∑ i : Fin n, ∑ j : Fin n,
      (if i.val < j.val ∧ adj i j = true then
        (C (c i j) + ∑ k : Fin n, C (d i j k) * X k) *
          (X i ^ 2 + X i * X j + X j ^ 2 - 1)
       else (0 : MvPolynomial (Fin n) R)).coeff m) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i.val < j.val ∧ adj i j = true then
          (if i = u then d i j w else 0) + (if j = u then d i j w else 0) else 0 := by
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    by_cases h : i.val < j.val ∧ adj i j = true
    · rw [if_pos h]
      simp only [if_pos h]
      have hij : i ≠ j := by intro hh; subst j; exact (Nat.lt_irrefl _) h.1
      exact coeff_double_fullF2 adj hsym u w i j (c i j) (d i j) huw hij huw0 h.2
    · have hg : ¬ (i < j ∧ adj i j = true) := by simpa using h
      rw [if_neg h]
      simp [hg]
  rw [hedges, ordered_edge_sum adj hsym hloop u w d] at he
  exact he

end PEqualNP.Outside.L_lib_7396

namespace PEqualNP.Outside.L_lib_7396

lemma isolate_neighbor {R : Type} [AddCommMonoid R] {n : ℕ}
    (adj : Fin n → Fin n → Bool)
    (no4 : ∀ a b1 b2 c0 : Fin n, a ≠ c0 → adj a b1 = true → adj b1 c0 = true →
      adj a b2 = true → adj b2 c0 = true → b1 = b2)
    (u v w : Fin n) (hvw : v ≠ w) (hvu : adj v u = true) (huw : adj u w = true)
    (hvw0 : adj v w = false) (f : Fin n → R)
    (hz : ∀ t, t ≠ w → adj v t = true → adj t w = false → f t = 0) :
    ∑ t : Fin n, (if adj v t = true then f t else 0) = f u := by
  classical
  have heval : (if adj v u = true then f u else (0 : R)) = f u := by simp [hvu]
  rw [← heval]
  apply Finset.sum_eq_single u
  · intro t _ htu
    by_cases hvt : adj v t = true
    · have htw : t ≠ w := by
        intro h
        subst t
        simp [hvw0] at hvt
      have htw0 : adj t w = false := by
        cases h : adj t w with
        | false => rfl
        | true =>
          have heq : u = t := no4 v u t w hvw hvu huw hvt h
          exact (htu heq.symm).elim
      simp [hvt, hz t htw hvt htw0]
    · simp [hvt]
  · simp

end PEqualNP.Outside.L_lib_7396
namespace PEqualNP.Outside.L_lib_7396

def orderedD {R : Type} {n : ℕ} (d : Fin n → Fin n → Fin n → R)
    (a b w : Fin n) : R := if a.val < b.val then d a b w else d b a w

lemma finish_from_square {R : Type} [CommRing R] {n : ℕ}
    (adj : Fin n → Fin n → Bool)
    (loop : ∀ a, adj a a = false)
    (sym : ∀ a b, adj a b = adj b a)
    (no3 : ∀ a b c, adj a b = true → adj b c = true → adj a c = false)
    (no4 : ∀ a b1 b2 c0 : Fin n, a ≠ c0 → adj a b1 = true → adj b1 c0 = true →
      adj a b2 = true → adj b2 c0 = true → b1 = b2)
    (d : Fin n → Fin n → Fin n → R)
    (first : ∀ u v w, u.val < v.val → adj u v = true → w ≠ u → w ≠ v →
      adj u w = false → adj v w = false → d u v w = 0)
    (square : ∀ a w, a ≠ w → adj a w = false →
      (∑ t : Fin n, if adj a t = true then orderedD d a t w else 0) = 0) :
    ∀ u v w, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = 0 := by
  intro u v w huv huv1 hwu hwv
  have hvu1 : adj v u = true := by rw [sym]; exact huv1
  have zero_other : ∀ a t w, a ≠ w → t ≠ w → adj a t = true → adj a w = false → adj t w = false →
      orderedD d a t w = 0 := by
    intro a t z haz htz hat haz0 htz0
    have hatne : a ≠ t := by
      intro h; subst t; rw [loop] at hat; contradiction
    rcases lt_or_gt_of_ne hatne with hlt | hgt
    · simp [orderedD, hlt, first a t z hlt hat (Ne.symm haz) (Ne.symm htz) haz0 htz0]
    · have hta : adj t a = true := by rw [sym]; exact hat
      have hn : ¬ a.val < t.val := by omega
      simp [orderedD, hn, first t a z hgt hta (Ne.symm htz) (Ne.symm haz) htz0 haz0]
  cases huw0 : adj u w with
  | false =>
    cases hvw0 : adj v w with
    | false => exact first u v w huv huv1 hwu hwv huw0 hvw0
    | true =>
      have H := isolate_neighbor adj no4 v u w (Ne.symm hwu) huv1 hvw0 huw0
        (fun t => orderedD d u t w)
        (fun t htw hut htw0 => zero_other u t w (Ne.symm hwu) htw hut huw0 htw0)
      have Hzero := square u w (Ne.symm hwu) huw0
      have hD : orderedD d u v w = 0 := H.symm.trans Hzero
      simpa [orderedD, huv] using hD
  | true =>
    have hvw0 : adj v w = false := by
      have h := no3 v u w hvu1 huw0
      exact h
    have H := isolate_neighbor adj no4 u v w (Ne.symm hwv) hvu1 huw0 hvw0
      (fun t => orderedD d v t w)
      (fun t htw hvt htw0 => zero_other v t w (Ne.symm hwv) htw hvt hvw0 htw0)
    have Hzero := square v w (Ne.symm hwv) hvw0
    have hD : orderedD d v u w = 0 := H.symm.trans Hzero
    have hn : ¬ v.val < u.val := by omega
    simpa [orderedD, hn] using hD

end PEqualNP.Outside.L_lib_7396

theorem PEqualNP.Outside.L_lib_7396 : (∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  (∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false) →
  (∀ a b1 b2 c0 : Fin n, a ≠ c0 → adj a b1 = true → adj b1 c0 = true →
    adj a b2 = true → adj b2 c0 = true → b1 = b2) →
  ∀ (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R),
    let X (v : Fin n) : MvPolynomial (Fin n) R := MvPolynomial.X v
    let C (r : R) : MvPolynomial (Fin n) R := MvPolynomial.C r
    let F1 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - (1 : MvPolynomial (Fin n) R)))
    let F2 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ) - (1 : MvPolynomial (Fin n) R))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - X v))
    (F1 = C lam →
      ∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = (0 : R)) ∧
    (F2 = C lam →
      ∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = (0 : R))) := by
  intro R inst n adj loop sym no3 no4 c d q lam
  constructor
  · intro he
    apply PEqualNP.Outside.L_lib_7396.finish_from_square adj loop sym no3 no4 d
    · intro u v w huv huv1 hwu hwv huw0 hvw0
      exact PEqualNP.Outside.L_lib_7396.firstCaseF1 adj c d q lam sym u v w huv huv1 (Ne.symm hwu) (Ne.symm hwv) huw0 hvw0 he
    · intro a w haw haw0
      simpa [PEqualNP.Outside.L_lib_7396.orderedD] using
        PEqualNP.Outside.L_lib_7396.squareCaseF1 adj c d q lam sym loop a w haw haw0 he
  · intro he
    apply PEqualNP.Outside.L_lib_7396.finish_from_square adj loop sym no3 no4 d
    · intro u v w huv huv1 hwu hwv huw0 hvw0
      exact PEqualNP.Outside.L_lib_7396.firstCaseF2 adj c d q lam sym u v w huv huv1 (Ne.symm hwu) (Ne.symm hwv) huw0 hvw0 he
    · intro a w haw haw0
      simpa [PEqualNP.Outside.L_lib_7396.orderedD] using
        PEqualNP.Outside.L_lib_7396.squareCaseF2 adj c d q lam sym loop a w haw haw0 he

