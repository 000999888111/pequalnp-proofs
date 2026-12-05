import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_356 :
  (∀ σ : Equiv.Perm (Fin 4),
      (∃ i : Fin 4, ({σ i, σ (i + 1)} : Finset (Fin 4)) = {0, 1}) →
      (∃ i : Fin 4, ({σ i, σ (i + 1)} : Finset (Fin 4)) = {2, 3}) →
      ((Finset.univ : Finset (Fin 4)).filter
          (fun i => (![0, 0, 0, 1] : Fin 4 → ℕ) (σ i) ≠ (![0, 0, 0, 1] : Fin 4 → ℕ) (σ (i + 1)))).card = 2)
  ∧
  (∀ σ : Equiv.Perm (Fin 4),
      (∃ i : Fin 4, ({σ i, σ (i + 1)} : Finset (Fin 4)) = {0, 1}) →
      (∃ i : Fin 4, ({σ i, σ (i + 1)} : Finset (Fin 4)) = {2, 3}) →
      ((Finset.univ : Finset (Fin 4)).filter
          (fun i => (![2, 2, 0, 1] : Fin 4 → ℕ) (σ i) ≠ (![2, 2, 0, 1] : Fin 4 → ℕ) (σ (i + 1)))).card = 3) := by
  decide +kernel
