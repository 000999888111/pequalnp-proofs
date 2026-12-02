import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7472 : (∀ (m n q s : ℕ) (T : Fin m → Fin n → Bool)
  (rows : Fin q → Fin m) (cols : Fin q → Fin n)
  (f : Fin m → Fin s) (g : Fin s → Fin n → Bool),
  (∀ i j : Fin q, T (rows i) (cols j) = decide (i = j)) →
  (∀ x : Fin m, ∀ y : Fin n, T x y = g (f x) y) →
  q ≤ s) := by
  intro m n q s T rows cols f g hDiag hFactor
  have hInjective : Function.Injective (fun i : Fin q => f (rows i)) := by
    intro i j hSame
    change f (rows i) = f (rows j) at hSame
    have hji : j = i := by
      apply of_decide_eq_true
      calc
        decide (j = i) = T (rows j) (cols i) := (hDiag j i).symm
        _ = g (f (rows j)) (cols i) := hFactor (rows j) (cols i)
        _ = g (f (rows i)) (cols i) := by rw [hSame]
        _ = T (rows i) (cols i) := (hFactor (rows i) (cols i)).symm
        _ = decide (i = i) := hDiag i i
        _ = true := by simp
    exact hji.symm
  simpa using Fintype.card_le_of_injective (fun i : Fin q => f (rows i)) hInjective
