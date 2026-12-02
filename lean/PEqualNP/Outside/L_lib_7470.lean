import Mathlib.LinearAlgebra.Matrix.Rank

namespace PEqualNP.Outside.L_lib_7470

end PEqualNP.Outside.L_lib_7470

theorem PEqualNP.Outside.L_lib_7470 : ∀ (K : Type) [Field K] (m n q : ℕ) (M : Matrix (Fin m) (Fin n) K)
  (rows : Fin q → Fin m) (cols : Fin q → Fin n),
  (∀ i j : Fin q, M (rows i) (cols j) = if i = j then 1 else 0) →
  q ≤ Matrix.rank M := by
  intro K _ m n q M rows cols h
  have hSub : M.submatrix rows cols = (1 : Matrix (Fin q) (Fin q) K) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.one_apply]
    exact h i j
  calc
    q = (1 : Matrix (Fin q) (Fin q) K).rank := by
      rw [Matrix.rank_one, Fintype.card_fin]
    _ = (M.submatrix rows cols).rank := by rw [hSub]
    _ ≤ M.rank := Matrix.rank_submatrix_le M rows cols
