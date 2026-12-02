import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7415 : (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (σ : Equiv.Perm (Fin n)),
  (∀ j : Fin n, M (σ j) j = (1 : ZMod 2)) →
  (∀ j k : Fin n, j.val < k.val → M (σ k) j = (0 : ZMod 2)) →
  M.det = (1 : ZMod 2)) ∧
(∀ (n i : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (U : Finset (Fin n)),
  i < n →
  U.card ≤ i →
  (∀ r : Fin n, r ∉ U → ∀ j : Fin n, j.val ≤ i → M r j = (0 : ZMod 2)) →
  M.det = (0 : ZMod 2)) := by
  constructor
  · intro n M σ hd hbelow
    let B : Matrix (Fin n) (Fin n) (ZMod 2) := M.submatrix σ id
    have hsign : (↑(↑(Equiv.Perm.sign σ) : ℤ) : ZMod 2) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h]
        decide
      · rw [h]
        decide
    have heq : B.det = M.det := by
      change (M.submatrix σ id).det = M.det
      rw [Matrix.det_permute, hsign, one_mul]
    have hUpper : B.IsUpperTriangular := by
      intro r j h
      exact hbelow j r h
    rw [← heq, Matrix.det_of_isUpperTriangular hUpper]
    have hB (j : Fin n) : B j j = 1 := hd j
    simp [hB]
  · intro n i M U hi hU hzero
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    let j : Fin (i + 1) ↪ Fin n := Fin.castLEEmb (by omega)
    let T : Finset (Fin n) := Finset.univ.map (j.trans σ.toEmbedding)
    have hCard : T.card = i + 1 := by simp [T]
    have hMiss : ∃ t : Fin (i + 1), σ (j t) ∉ U := by
      by_contra hn
      have hSub : T ⊆ U := by
        intro r hr
        obtain ⟨t, _, he⟩ := Finset.mem_map.mp hr
        rw [← he]
        exact not_not.mp (fun h => hn ⟨t,h⟩)
      have hle := Finset.card_le_card hSub
      omega
    obtain ⟨t, ht⟩ := hMiss
    have hj : (j t).val ≤ i := Nat.le_of_lt_succ t.isLt
    have hz : M (σ (j t)) (j t) = 0 := hzero _ ht _ hj
    have hProd : (∏ x : Fin n, M (σ x) x) = 0 :=
      Finset.prod_eq_zero (f := fun x : Fin n => M (σ x) x) (Finset.mem_univ (j t)) hz
    rw [hProd, smul_zero]
