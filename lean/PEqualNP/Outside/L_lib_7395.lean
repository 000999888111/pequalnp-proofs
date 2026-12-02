import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7395

open MvPolynomial

variable {R : Type} [CommRing R] {n : ℕ}

lemma cadd (p q : MvPolynomial (Fin n) R) (m : Fin n →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp

noncomputable def em (u v : Fin n) : Fin n →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1

lemma em_degree (u v : Fin n) : (em u v).degree = 2 := by
  simp [em, Finsupp.degree_single]

lemma em_apply_le (u v : Fin n) (huv : u ≠ v) (a : Fin n) : em u v a ≤ 1 := by
  simp only [em, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : u = a <;> by_cases h2 : v = a
  · exact absurd (h1.trans h2.symm) huv
  all_goals simp [h1, h2]

lemma coeff_hom (u v : Fin n) {p : MvPolynomial (Fin n) R} {k : ℕ}
    (hp : p.IsHomogeneous k) (hk : k ≠ 2) : p.coeff (em u v) = 0 :=
  hp.coeff_eq_zero (by rw [em_degree]; exact fun h => hk h.symm)

lemma coeff_sq (u v : Fin n) (huv : u ≠ v) (a : Fin n) :
    ((X a : MvPolynomial (Fin n) R) ^ (2 : ℕ)).coeff (em u v) = 0 := by
  rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right]
  intro h
  have h1 := em_apply_le u v huv a
  rw [← h] at h1
  simp at h1

lemma coeff_XX (u v a b : Fin n) (huv : u.val < v.val) (hab : a.val < b.val) :
    ((X a : MvPolynomial (Fin n) R) * X b).coeff (em u v) = if a = u ∧ b = v then 1 else 0 := by
  have hm : (X a : MvPolynomial (Fin n) R) * X b =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    simp [X]
  rw [hm, coeff_monomial]
  by_cases hc : a = u ∧ b = v
  · obtain ⟨rfl, rfl⟩ := hc
    simp [em]
  · rw [ite_eq_right hc, ite_eq_right]
    intro h
    apply hc
    have ha := DFunLike.congr_fun h a
    have hb := DFunLike.congr_fun h b
    simp only [em, Finsupp.add_apply, Finsupp.single_apply] at ha hb
    have hab' : a ≠ b := fun e => by subst e; omega
    have huv' : u ≠ v := fun e => by subst e; omega
    by_cases h1 : u = a <;> by_cases h2 : v = a <;> by_cases h3 : u = b <;>
      by_cases h4 : v = b <;> simp_all; omega

lemma S_hom (d : Fin n → R) :
    (Finset.univ.sum (fun w : Fin n => C (d w) * (X w : MvPolynomial (Fin n) R))).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun w _ => by
    simpa using (isHomogeneous_C (Fin n) (d w)).mul (isHomogeneous_X R w))

lemma Q_hom (a b : Fin n) :
    ((X a : MvPolynomial (Fin n) R) ^ (2 : ℕ) + X a * X b + X b ^ (2 : ℕ)).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow a 2).add ((isHomogeneous_X R a).mul (isHomogeneous_X R b))).add
    (isHomogeneous_X_pow b 2)

lemma coeff_edge (u v a b : Fin n) (huv : u.val < v.val) (hab : a.val < b.val) (c : R)
    (d : Fin n → R) :
    ((C c + Finset.univ.sum (fun w : Fin n => C (d w) * X w)) *
      ((X a : MvPolynomial (Fin n) R) ^ (2 : ℕ) + X a * X b + X b ^ (2 : ℕ))).coeff (em u v) =
      if a = u ∧ b = v then c else 0 := by
  have huv' : u ≠ v := fun e => by subst e; omega
  rw [add_mul, cadd, coeff_C_mul,
    coeff_hom u v ((S_hom d).mul (Q_hom a b)) (by norm_num), cadd, cadd,
    coeff_sq u v huv', coeff_sq u v huv', coeff_XX u v a b huv hab]
  split_ifs <;> simp

lemma coeff_edge' (u v a b : Fin n) (huv : u.val < v.val) (hab : a.val < b.val) (c : R)
    (d : Fin n → R) :
    ((C c + Finset.univ.sum (fun w : Fin n => C (d w) * X w)) *
      ((X a : MvPolynomial (Fin n) R) ^ (2 : ℕ) + X a * X b + X b ^ (2 : ℕ) - 1)).coeff (em u v) =
      if a = u ∧ b = v then c else 0 := by
  rw [mul_sub, coeff_sub, coeff_edge u v a b huv hab, mul_one, cadd,
    coeff_hom u v (isHomogeneous_C (Fin n) c) (by norm_num),
    coeff_hom u v (S_hom d) (by norm_num)]
  simp

lemma coeff_lam (u v : Fin n) (lam : R) : (C lam : MvPolynomial (Fin n) R).coeff (em u v) = 0 :=
  coeff_hom u v (isHomogeneous_C (Fin n) lam) (by norm_num)

lemma coeff_q1 (u v : Fin n) (q : Fin n → R) :
    (Finset.univ.sum (fun w : Fin n =>
      C (q w) * ((X w : MvPolynomial (Fin n) R) ^ (3 : ℕ) - 1))).coeff (em u v) = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero (fun w _ => ?_)
  rw [coeff_C_mul, coeff_sub, coeff_hom u v (isHomogeneous_X_pow w 3) (by norm_num),
    coeff_hom u v (isHomogeneous_one (Fin n) R) (by norm_num)]
  simp

lemma coeff_q2 (u v : Fin n) (q : Fin n → R) :
    (Finset.univ.sum (fun w : Fin n =>
      C (q w) * ((X w : MvPolynomial (Fin n) R) ^ (3 : ℕ) - X w))).coeff (em u v) = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero (fun w _ => ?_)
  rw [coeff_C_mul, coeff_sub, coeff_hom u v (isHomogeneous_X_pow w 3) (by norm_num),
    coeff_hom u v (isHomogeneous_X R w) (by norm_num)]
  simp

lemma double_sum (u v : Fin n) (huv : u.val < v.val) (adj : Fin n → Fin n → Bool)
    (hadj : adj u v = true) (c : Fin n → Fin n → R) (f : Fin n → Fin n → MvPolynomial (Fin n) R)
    (hf : ∀ a b : Fin n, a.val < b.val → (f a b).coeff (em u v) = if a = u ∧ b = v then c a b else 0) :
    ((Finset.univ : Finset (Fin n)).sum (fun a : Fin n =>
      (Finset.univ : Finset (Fin n)).sum (fun b : Fin n =>
        if a.val < b.val ∧ adj a b = true then f a b else 0))).coeff (em u v) = c u v := by
  rw [coeff_sum, Finset.sum_eq_single u]
  · rw [coeff_sum, Finset.sum_eq_single v]
    · rw [ite_eq_left ⟨huv, hadj⟩, hf u v huv, ite_eq_left ⟨rfl, rfl⟩]
    · intro b _ hb
      split_ifs with h
      · rw [hf u b h.1, ite_eq_right (fun e => hb e.2)]
      · simp
    · simp
  · intro a _ ha
    rw [coeff_sum]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    split_ifs with h
    · rw [hf a b h.1, ite_eq_right (fun e => ha e.1)]
    · simp
  · simp

end PEqualNP.Outside.L_lib_7395

theorem PEqualNP.Outside.L_lib_7395 : (∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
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
      ∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) ∧
    (F2 = C lam →
      ∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R))) := by
  intro R _ n adj _ _ c d q lam
  dsimp only
  constructor
  · intro h u v huv hadj
    have h' := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (PEqualNP.Outside.L_lib_7395.em u v)) h
    rw [PEqualNP.Outside.L_lib_7395.cadd, PEqualNP.Outside.L_lib_7395.coeff_q1, add_zero, PEqualNP.Outside.L_lib_7395.coeff_lam,
      PEqualNP.Outside.L_lib_7395.double_sum u v huv adj hadj c _ (fun a b hab => PEqualNP.Outside.L_lib_7395.coeff_edge u v a b huv hab (c a b) (d a b))]
      at h'
    exact h'
  · intro h u v huv hadj
    have h' := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (PEqualNP.Outside.L_lib_7395.em u v)) h
    rw [PEqualNP.Outside.L_lib_7395.cadd, PEqualNP.Outside.L_lib_7395.coeff_q2, add_zero, PEqualNP.Outside.L_lib_7395.coeff_lam,
      PEqualNP.Outside.L_lib_7395.double_sum u v huv adj hadj c _ (fun a b hab => PEqualNP.Outside.L_lib_7395.coeff_edge' u v a b huv hab (c a b) (d a b))]
      at h'
    exact h'
