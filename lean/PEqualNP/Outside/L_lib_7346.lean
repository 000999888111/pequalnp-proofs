import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7346 : ∀ {F : Type} [Field F], (2 : F) = 0 → ∀ (n : ℕ), 0 < n → ∀ (Q : Fin (n + 1) → Fin n → Fin n → F) (c : Fin (n + 1) → F) (x : Fin n → F), let J : Fin (n + 1) → Fin n → F := fun i j => Finset.univ.sum (fun k : Fin n => (Q i j k + Q i k j) * x k); let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.of (fun i col => if h : col.val < n then J i ⟨col.val, h⟩ else c i); (∀ i : Fin (n + 1), Finset.univ.sum (fun j : Fin n => J i j * x j) = 0) ∧ Matrix.det M = 0 := by
  classical
  intro F _ h2 n hn Q c x
  dsimp only
  let J : Fin (n + 1) → Fin n → F := fun i j => ∑ k, (Q i j k + Q i k j) * x k
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.of (fun i col => if h : col.val < n then J i ⟨col.val, h⟩ else c i)
  change (∀ i, ∑ j, J i j * x j = 0) ∧ M.det = 0
  have hj : ∀ i, ∑ j, J i j * x j = 0 := by
    intro i
    simp only [J, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    have hs : (∑ j : Fin n, ∑ k : Fin n, Q i k j * x k * x j) =
        ∑ j : Fin n, ∑ k : Fin n, Q i j k * x k * x j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hs, ← two_mul, h2, zero_mul]
  refine ⟨hj, ?_⟩
  by_cases hx : x = 0
  · apply Matrix.det_eq_zero_of_column_eq_zero (⟨0, by omega⟩ : Fin (n + 1))
    intro i
    simp [M, J, hx, hn]
  · let v : Fin (n + 1) → F := fun col => if h : col.val < n then x ⟨col.val, h⟩ else 0
    have hv : Matrix.mulVec M v = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simpa [M, v] using hj i
    by_contra hd
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hv
    apply hx
    funext j
    have he := congrFun hz j.castSucc
    simpa [v] using he
