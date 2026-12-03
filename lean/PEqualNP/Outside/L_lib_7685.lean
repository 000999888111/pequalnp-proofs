import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7685 :
    let V : Fin 7 → Fin 7 → ℤ := fun i k =>
      if k = i then (1 : ℤ) else if k = i + 1 then -1 else 0;
    (∀ i : Fin 7, (Finset.univ : Finset (Fin 7)).sum (fun k => V i k * V i k) = 2) ∧
    (∀ i : Fin 7, (Finset.univ : Finset (Fin 7)).sum (fun k => V i k * V (i + 1) k) = -1) ∧
    (∀ i : Fin 7, (Finset.univ : Finset (Fin 7)).sum (fun k => V i k * V (i + 2) k) = 0) ∧
    (∀ i : Fin 7, (Finset.univ : Finset (Fin 7)).sum (fun k => V i k * V (i + 3) k) = 0) ∧
    (∀ k : Fin 7, (Finset.univ : Finset (Fin 7)).sum (fun i => V i k) = 0) := by
  intro V
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
