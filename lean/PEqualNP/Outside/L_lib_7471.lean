import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7471 : ∀ (m n q k : ℕ) (T : Fin m → Fin n → Bool)
  (rows : Fin q → Fin m) (cols : Fin q → Fin n)
  (A : Fin k → Finset (Fin m)) (B : Fin k → Finset (Fin n)),
  (∀ i j : Fin q, T (rows i) (cols j) = decide (i = j)) →
  (∀ x : Fin m, ∀ y : Fin n, T x y = true ↔ ∃ t : Fin k, x ∈ A t ∧ y ∈ B t) →
  q ≤ k := by
  classical
  intro m n q k T rows cols A B hdiag hcover
  have diagonal (i : Fin q) : ∃ t : Fin k, rows i ∈ A t ∧ cols i ∈ B t := by
    apply (hcover (rows i) (cols i)).mp
    simp [hdiag]
  choose rect hrow hcol using diagonal
  have distinct : Function.Injective rect := by
    intro i j same
    have hij : T (rows i) (cols j) = true :=
      (hcover (rows i) (cols j)).mpr ⟨rect i, hrow i, same.symm ▸ hcol j⟩
    simpa only [hdiag, decide_eq_true_eq] using hij
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective rect distinct
