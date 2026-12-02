import Mathlib
import PEqualNP.Defs

open MvPolynomial

namespace PEqualNP.Outside.L_lib_7463

noncomputable def PP (n : ℕ) (R : Type) [CommRing R] (A : Fin n → Fin n → Fin n → R)
    (B : Fin n → Fin n → R) : MvPolynomial (Fin n) R :=
  (Finset.univ : Finset (Fin n)).sum (fun u =>
    ((Finset.univ : Finset (Fin n)).filter (fun v => u < v)).sum (fun v =>
      MvPolynomial.C (B u v) * (MvPolynomial.X u ^ 2 * MvPolynomial.X v + MvPolynomial.X u * MvPolynomial.X v ^ 2) +
      (Finset.univ : Finset (Fin n)).sum (fun w =>
        MvPolynomial.C (A u v w) * (MvPolynomial.X w * (MvPolynomial.X u ^ 2 + MvPolynomial.X u * MvPolynomial.X v + MvPolynomial.X v ^ 2 - 1)))))

noncomputable def m3 {n : ℕ} (u v w : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1

theorem m3_apply {n : ℕ} (u v w x : Fin n) :
    m3 u v w x = (if u = x then 1 else 0) + (if v = x then 1 else 0) + (if w = x then 1 else 0) := by
  simp only [m3, Finsupp.add_apply, Finsupp.single_apply]

theorem m3_le_one {n : ℕ} {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (x : Fin n) :
    m3 u v w x ≤ 1 := by
  rw [m3_apply]
  split_ifs <;> simp_all

theorem m3_mem {n : ℕ} {u v w x : Fin n} (h : 1 ≤ m3 u v w x) : x = u ∨ x = v ∨ x = w := by
  rw [m3_apply] at h
  by_cases h1 : x = u
  · exact Or.inl h1
  by_cases h2 : x = v
  · exact Or.inr (Or.inl h2)
  by_cases h3 : x = w
  · exact Or.inr (Or.inr h3)
  rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h3)] at h
  omega

theorem m3_degree {n : ℕ} (u v w : Fin n) : Finsupp.degree (m3 u v w) = 3 := by
  simp [m3]

theorem X_eq_mono {n : ℕ} {R : Type} [CommRing R] (a : Fin n) :
    (X a : MvPolynomial (Fin n) R) = monomial (Finsupp.single a 1) 1 := by
  rw [← X_pow_eq_monomial, pow_one]

theorem coeff_X_mul_X_sq {n : ℕ} {R : Type} [CommRing R] (m : Fin n →₀ ℕ) (hm : ∀ x, m x ≤ 1)
    (c a : Fin n) : (X c * X a ^ 2 : MvPolynomial (Fin n) R).coeff m = 0 := by
  rw [X_pow_eq_monomial, X_eq_mono, monomial_mul_monomial, one_mul, coeff_monomial]
  apply ite_eq_right
  intro h
  have h1 := hm a
  rw [← h, Finsupp.add_apply, Finsupp.single_eq_same] at h1
  omega

theorem coeff_X_deg3 {n : ℕ} {R : Type} [CommRing R] (m : Fin n →₀ ℕ) (hm3 : Finsupp.degree m = 3)
    (c : Fin n) : (X c : MvPolynomial (Fin n) R).coeff m = 0 := by
  rw [coeff_X]
  apply ite_eq_right
  intro h
  rw [← h, Finsupp.degree_single] at hm3
  omega

theorem coeff_X3 {n : ℕ} {R : Type} [CommRing R] (m : Fin n →₀ ℕ) (a b c : Fin n) :
    (X c * (X a * X b) : MvPolynomial (Fin n) R).coeff m =
      if Finsupp.single c 1 + (Finsupp.single a 1 + Finsupp.single b 1) = m then 1 else 0 := by
  rw [X_eq_mono c, X_eq_mono a, X_eq_mono b, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
    coeff_monomial]

theorem coeff_B {n : ℕ} {R : Type} [CommRing R] (m : Fin n →₀ ℕ) (hm : ∀ x, m x ≤ 1) (a b : Fin n)
    (r : R) : (C r * (X a ^ 2 * X b + X a * X b ^ 2) : MvPolynomial (Fin n) R).coeff m = 0 := by
  rw [coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm (X a ^ 2 : MvPolynomial (Fin n) R) (X b),
    coeff_X_mul_X_sq m hm b a, coeff_X_mul_X_sq m hm a b]
  simp

theorem coeff_A {n : ℕ} {R : Type} [CommRing R] (m : Fin n →₀ ℕ) (hm : ∀ x, m x ≤ 1)
    (hm3 : Finsupp.degree m = 3) (a b c : Fin n) (r : R) :
    (C r * (X c * (X a ^ 2 + X a * X b + X b ^ 2 - 1)) : MvPolynomial (Fin n) R).coeff m =
      r * (if Finsupp.single c 1 + (Finsupp.single a 1 + Finsupp.single b 1) = m then 1 else 0) := by
  have e : (X c * (X a ^ 2 + X a * X b + X b ^ 2 - 1) : MvPolynomial (Fin n) R) =
      X c * X a ^ 2 + X c * (X a * X b) + X c * X b ^ 2 - X c := by ring
  rw [coeff_C_mul, e, coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_X_sq m hm c a,
    coeff_X_mul_X_sq m hm c b, coeff_X_deg3 m hm3 c, coeff_X3]
  ring

theorem key_term {n : ℕ} {R : Type} [CommRing R] (adj : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ adj u u) (hsymm : ∀ u v, adj u v → adj v u)
    (A : Fin n → Fin n → Fin n → R)
    (hAsupp : ∀ u v w, (¬ adj u v ∨ w = u ∨ w = v) → A u v w = 0)
    {u v w : Fin n} (huv : u < v) (hwu : w ≠ u) (hwv : w ≠ v) (huw : ¬ adj u w) (hvw : ¬ adj v w)
    {a b c : Fin n} (hab : a < b) :
    A a b c * (if Finsupp.single c 1 + (Finsupp.single a 1 + Finsupp.single b 1) = m3 u v w
        then (1 : R) else 0) =
      if a = u ∧ b = v ∧ c = w then A u v w else 0 := by
  by_cases hA : A a b c = 0
  · rw [hA, zero_mul]
    split_ifs with h
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact hA.symm
    · rfl
  · have hadj : adj a b := by
      by_contra h
      exact hA (hAsupp a b c (Or.inl h))
    have hca : c ≠ a := fun h => hA (hAsupp a b c (Or.inr (Or.inl h)))
    have hcb : c ≠ b := fun h => hA (hAsupp a b c (Or.inr (Or.inr h)))
    by_cases heq : Finsupp.single c 1 + (Finsupp.single a 1 + Finsupp.single b 1) = m3 u v w
    · rw [ite_eq_left heq, mul_one]
      have mem : ∀ x, 1 ≤ (Finsupp.single c 1 + (Finsupp.single a 1 + Finsupp.single b 1) : Fin n →₀ ℕ) x →
          x = u ∨ x = v ∨ x = w := by
        intro x hx
        rw [heq] at hx
        exact m3_mem hx
      have ha := mem a (by
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        omega)
      have hb := mem b (by
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        omega)
      have hc := mem c (by
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        omega)
      have haw : a ≠ w := by
        intro h
        rw [h] at hadj
        rcases hb with h' | h' | h'
        · rw [h'] at hadj
          exact huw (hsymm _ _ hadj)
        · rw [h'] at hadj
          exact hvw (hsymm _ _ hadj)
        · rw [h'] at hadj
          exact hirr _ hadj
      have hbw : b ≠ w := by
        intro h
        rw [h] at hadj
        rcases ha with h' | h' | h'
        · rw [h'] at hadj
          exact huw hadj
        · rw [h'] at hadj
          exact hvw hadj
        · rw [h'] at hadj
          exact hirr _ hadj
      have hau : a = u := by
        rcases ha with h | h | h
        · exact h
        · exfalso
          rcases hb with h' | h' | h'
          · rw [h, h'] at hab
            exact lt_asymm huv hab
          · rw [h, h'] at hab
            exact lt_irrefl _ hab
          · exact hbw h'
        · exact absurd h haw
      have hbv : b = v := by
        rcases hb with h | h | h
        · exfalso
          rw [hau, h] at hab
          exact lt_irrefl _ hab
        · exact h
        · exact absurd h hbw
      have hcw : c = w := by
        rcases hc with h | h | h
        · exact absurd (h.trans hau.symm) hca
        · exact absurd (h.trans hbv.symm) hcb
        · exact h
      rw [ite_eq_left ⟨hau, hbv, hcw⟩, hau, hbv, hcw]
    · rw [ite_eq_right heq, mul_zero, ite_eq_right]
      rintro ⟨rfl, rfl, rfl⟩
      apply heq
      simp only [m3]
      abel

theorem coeff_PP {n : ℕ} {R : Type} [CommRing R] (adj : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ adj u u) (hsymm : ∀ u v, adj u v → adj v u)
    (A : Fin n → Fin n → Fin n → R) (B : Fin n → Fin n → R)
    (hAsupp : ∀ u v w, (¬ adj u v ∨ w = u ∨ w = v) → A u v w = 0)
    {u v w : Fin n} (huv : u < v) (hwu : w ≠ u) (hwv : w ≠ v) (huw : ¬ adj u w) (hvw : ¬ adj v w) :
    (PP n R A B).coeff (m3 u v w) = A u v w := by
  have hne : u ≠ v := ne_of_lt huv
  have hm : ∀ x, m3 u v w x ≤ 1 := m3_le_one hne (Ne.symm hwu) (Ne.symm hwv)
  have hm3 := m3_degree u v w
  have e1 : (PP n R A B).coeff (m3 u v w) =
      ∑ a, ∑ b ∈ (Finset.univ : Finset (Fin n)).filter (fun b => a < b), ∑ c,
        (if a = u ∧ b = v ∧ c = w then A u v w else 0) := by
    simp only [PP, coeff_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b hb
    have hab : a < b := (Finset.mem_filter.mp hb).2
    rw [coeff_B _ hm, zero_add]
    apply Finset.sum_congr rfl
    intro c _
    rw [coeff_A _ hm hm3]
    exact key_term adj hirr hsymm A hAsupp huv hwu hwv huw hvw hab
  rw [e1, Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single w]
      · simp
      · intro c _ hc
        simp [hc]
      · intro h
        exact absurd (Finset.mem_univ w) h
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro c _
      simp [hb]
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩) h
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro c _
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ u) h

theorem main_case {n : ℕ} {R : Type} [CommRing R] (adj : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ adj u u) (hsymm : ∀ u v, adj u v → adj v u)
    (A : Fin n → Fin n → Fin n → R) (B : Fin n → Fin n → R)
    (hAsupp : ∀ u v w, (¬ adj u v ∨ w = u ∨ w = v) → A u v w = 0)
    (hP : (PP n R A B).totalDegree ≤ 2)
    {u v w : Fin n} (huv : u < v) (hwu : w ≠ u) (hwv : w ≠ v) (huw : ¬ adj u w) (hvw : ¬ adj v w) :
    A u v w = 0 := by
  rw [← coeff_PP adj hirr hsymm A B hAsupp huv hwu hwv huw hvw]
  apply coeff_eq_zero_of_totalDegree_lt
  show (PP n R A B).totalDegree < Finsupp.degree (m3 u v w)
  rw [m3_degree]
  omega

end PEqualNP.Outside.L_lib_7463

theorem PEqualNP.Outside.L_lib_7463 : (∀ (n : ℕ) (R : Type) [CommRing R] (adj : Fin n → Fin n → Prop),
  (∀ u, ¬ adj u u) → (∀ u v, adj u v → adj v u) →
  ∀ (A : Fin n → Fin n → Fin n → R) (B : Fin n → Fin n → R),
    (∀ u v w, A u v w = A v u w) →
    (∀ u v w, (¬ adj u v ∨ w = u ∨ w = v) → A u v w = 0) →
    (∀ u v, B u v = B v u) →
    (∀ u v, ¬ adj u v → B u v = 0) →
    let P : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u =>
        ((Finset.univ : Finset (Fin n)).filter (fun v => u < v)).sum (fun v =>
          MvPolynomial.C (B u v) * (MvPolynomial.X u ^ 2 * MvPolynomial.X v + MvPolynomial.X u * MvPolynomial.X v ^ 2) +
          (Finset.univ : Finset (Fin n)).sum (fun w =>
            MvPolynomial.C (A u v w) * (MvPolynomial.X w * (MvPolynomial.X u ^ 2 + MvPolynomial.X u * MvPolynomial.X v + MvPolynomial.X v ^ 2 - 1)))))
    P.totalDegree ≤ 2 →
    ∀ u v w : Fin n, ¬ adj u w → ¬ adj v w → A u v w = 0) := by
  intro n R _ adj hirr hsymm A B hAsymm hAsupp hBsymm hBsupp P hP u v w huw hvw
  by_cases hc : (¬ adj u v ∨ w = u ∨ w = v)
  · exact hAsupp u v w hc
  · have huv : adj u v := by
      by_contra h
      exact hc (Or.inl h)
    have hwu : w ≠ u := fun h => hc (Or.inr (Or.inl h))
    have hwv : w ≠ v := fun h => hc (Or.inr (Or.inr h))
    have hne : u ≠ v := by
      intro h
      rw [h] at huv
      exact hirr _ huv
    have hP' : (PEqualNP.Outside.L_lib_7463.PP n R A B).totalDegree ≤ 2 := hP
    rcases lt_trichotomy u v with hlt | heq | hlt
    · exact PEqualNP.Outside.L_lib_7463.main_case adj hirr hsymm A B hAsupp hP' hlt hwu hwv huw hvw
    · exact absurd heq hne
    · rw [hAsymm u v w]
      exact PEqualNP.Outside.L_lib_7463.main_case adj hirr hsymm A B hAsupp hP' hlt hwv hwu hvw huw
