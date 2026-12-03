import PEqualNP.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PEqualNP.Outside.L_lib_7532_aux

lemma rank_add_le {K : Type} [Field K] {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) K) : (X + Y).rank ≤ X.rank + Y.rank := by
  change Module.finrank K (LinearMap.range (X + Y).mulVecLin) ≤
    Module.finrank K (LinearMap.range X.mulVecLin) +
      Module.finrank K (LinearMap.range Y.mulVecLin)
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_sum_le {K : Type} [Field K] {m n : ℕ} {ι : Type}
    (s : Finset ι) (F : ι → Matrix (Fin m) (Fin n) K) :
    (s.sum F).rank ≤ s.sum (fun t => (F t).rank) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

end PEqualNP.Outside.L_lib_7532_aux

open PEqualNP.Outside.L_lib_7532_aux in
theorem PEqualNP.Outside.L_lib_7532 : ∀ {K : Type} [Field K] (m n k : ℕ)
  (D : Matrix (Fin m) (Fin n) K)
  (A : Fin k → Fin m → Bool) (B : Fin k → Fin n → Bool),
  (∀ (i : Fin m) (j : Fin n), D i j ≠ 0 → ∃! t : Fin k, A t i = true ∧ B t j = true) →
  D.rank ≤ Finset.univ.sum (fun t : Fin k =>
    (Matrix.of fun (i : Fin m) (j : Fin n) =>
      if A t i = true ∧ B t j = true then D i j else 0).rank) := by
  classical
  intro K _ m n k D A B h
  let F : Fin k → Matrix (Fin m) (Fin n) K := fun t =>
    Matrix.of (fun i j => if A t i = true ∧ B t j = true then D i j else 0)
  have hentry (i : Fin m) (j : Fin n) : D i j = Finset.univ.sum (fun t => F t i j) := by
    change D i j = Finset.univ.sum (fun t =>
      if A t i = true ∧ B t j = true then D i j else 0)
    by_cases hz : D i j = 0
    · simp [hz]
    · obtain ⟨t, ht, hu⟩ := h i j hz
      rw [Finset.sum_eq_single t]
      · exact (ite_eq_left ht).symm
      · intro b _ hbt
        have hn : ¬ (A b i = true ∧ B b j = true) := by
          intro hb
          exact hbt (hu b hb)
        exact ite_eq_right hn
      · simp
  have hD : D = Finset.univ.sum F := by
    ext i j
    simpa only [Matrix.sum_apply] using hentry i j
  have heq := congrArg (fun M : Matrix (Fin m) (Fin n) K => M.rank) hD
  exact heq.trans_le (rank_sum_le Finset.univ F)
