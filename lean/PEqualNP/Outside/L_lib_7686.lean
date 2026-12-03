import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7686_aux

open MvPolynomial Finset

theorem pderiv_bind₁' {σ τ R : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (φ : σ → MvPolynomial τ R) (b : τ) (p : MvPolynomial σ R) :
    pderiv b (bind₁ φ p) = ∑ i, bind₁ φ (pderiv i p) * pderiv b (φ i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, bind₁_X_right, Derivation.leibniz, hp]
    have : ∀ j, bind₁ φ (pderiv j (p * X i)) * pderiv b (φ j) =
        φ i * (bind₁ φ (pderiv j p) * pderiv b (φ j)) +
          (if j = i then bind₁ φ p * pderiv b (φ j) else 0) := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : j = i
      · subst h; simp; ring
      · simp [h, Pi.single_apply]; ring
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib, ← mul_sum, sum_ite_eq']
    simp [smul_eq_mul]
    ring

noncomputable def jac {K : Type} [Field K] {n : ℕ} (F : Fin n → MvPolynomial (Fin n) K)
    (a : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun (k j : Fin n) => MvPolynomial.eval a (MvPolynomial.pderiv j (F k)))

theorem jac_bind {K : Type} [Field K] {n : ℕ} (F f : Fin n → MvPolynomial (Fin n) K)
    (a : Fin n → K) :
    jac (fun k => bind₁ f (F k)) a = jac F (fun i => eval a (f i)) * jac f a := by
  ext k j
  simp only [jac, Matrix.of_apply, Matrix.mul_apply, pderiv_bind₁', map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem comp_append {K : Type} [Field K] {n : ℕ} (l1 l2 : List (Fin n → MvPolynomial (Fin n) K)) :
    ∀ k, List.foldr (fun g acc k => MvPolynomial.bind₁ acc (g k)) MvPolynomial.X (l1 ++ l2) k =
      bind₁ (List.foldr (fun g acc k => MvPolynomial.bind₁ acc (g k)) MvPolynomial.X l2)
        (List.foldr (fun g acc k => MvPolynomial.bind₁ acc (g k)) MvPolynomial.X l1 k) := by
  induction l1 with
  | nil => intro k; simp
  | cons g l1 ih =>
    intro k
    simp only [List.cons_append, List.foldr_cons]
    rw [bind₁_bind₁]
    have hf := funext ih
    rw [hf]

end PEqualNP.Outside.L_lib_7686_aux

open PEqualNP.Outside.L_lib_7686_aux in
theorem PEqualNP.Outside.L_lib_7686 : ∀ {K : Type} [Field K] (n : ℕ)
  (top bot : List (Fin n → MvPolynomial (Fin n) K))
  (mid : Fin n → MvPolynomial (Fin n) K)
  (a : Fin n → K),
  let comp : List (Fin n → MvPolynomial (Fin n) K) → (Fin n → MvPolynomial (Fin n) K) :=
    List.foldr (fun g acc k => MvPolynomial.bind₁ acc (g k)) MvPolynomial.X
  let b : Fin n → K := fun i => MvPolynomial.eval a (comp bot i)
  Matrix.rank (Matrix.of (fun (k j : Fin n) =>
    MvPolynomial.eval a (MvPolynomial.pderiv j (comp (top ++ (mid :: bot)) k)))) ≤
  Matrix.rank (Matrix.of (fun (k j : Fin n) =>
    MvPolynomial.eval b (MvPolynomial.pderiv j (mid k)))) := by
  intro K _ n top bot mid a comp b
  have h1 : (fun k => comp (top ++ (mid :: bot)) k) =
      fun k => MvPolynomial.bind₁ (comp (mid :: bot)) (comp top k) := by
    funext k; exact comp_append top (mid :: bot) k
  have h2 : comp (mid :: bot) = fun k => MvPolynomial.bind₁ (comp bot) (mid k) := rfl
  have e1 : Matrix.of (fun (k j : Fin n) =>
      MvPolynomial.eval a (MvPolynomial.pderiv j (comp (top ++ (mid :: bot)) k))) =
      jac (fun k => comp (top ++ (mid :: bot)) k) a := rfl
  have e2 : Matrix.of (fun (k j : Fin n) =>
      MvPolynomial.eval b (MvPolynomial.pderiv j (mid k))) = jac mid b := rfl
  rw [e1, e2, h1, jac_bind, h2, jac_bind]
  refine le_trans (Matrix.rank_mul_le_right _ _) ?_
  exact Matrix.rank_mul_le_left _ _
