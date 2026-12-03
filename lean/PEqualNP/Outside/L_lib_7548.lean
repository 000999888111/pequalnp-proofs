import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7548 :
∀ (s : Fin 4 → ℤ), (∀ i : Fin 4, s i = 1 ∨ s i = -1) →
  ((Finset.univ.sum s) % 3 = 0 ↔ Finset.univ.sum s = 0) := by
  intro s hs
  have hsum : Finset.univ.sum s = s 0 + s 1 + s 2 + s 3 := by
    simp [Fin.sum_univ_four]
  rw [hsum]
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;>
    rcases hs 2 with h2 | h2 <;> rcases hs 3 with h3 | h3 <;> omega
