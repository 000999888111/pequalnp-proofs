import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_307 : (
  ∀ (m n : Nat) (weight : Fin n → ℚ) (base : Fin n → Finset (Fin m))
      (a b c d : Fin n → Fin m) (score : Finset (Fin m) → ℚ),
    let mixed := fun (i : Fin n) (e f : Fin m) =>
      score (((base i).erase e).erase f) - score ((base i).erase e) -
        score ((base i).erase f) + score (base i)
    (Finset.univ.sum (fun i => weight i *
      (score ((base i).erase (a i)) + score ((base i).erase (b i)))) =
      Finset.univ.sum (fun i => weight i *
        (score ((base i).erase (c i)) + score ((base i).erase (d i))))) →
    Finset.univ.sum (fun i => weight i *
      (score (((base i).erase (a i)).erase (b i)) -
        score (((base i).erase (c i)).erase (d i)))) =
      Finset.univ.sum (fun i => weight i * (mixed i (a i) (b i) - mixed i (c i) (d i)))
  ) := by
  intro m n weight base a b c d score mixed h
  have key : ∀ i, weight i * (mixed i (a i) (b i) - mixed i (c i) (d i)) =
      weight i * (score (((base i).erase (a i)).erase (b i)) -
        score (((base i).erase (c i)).erase (d i))) -
      weight i * (score ((base i).erase (a i)) + score ((base i).erase (b i))) +
      weight i * (score ((base i).erase (c i)) + score ((base i).erase (d i))) := by
    intro i
    simp only [mixed]
    ring
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_sub_distrib, h]
  ring
