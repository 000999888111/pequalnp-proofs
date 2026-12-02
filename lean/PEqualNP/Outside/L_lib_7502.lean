import Mathlib

theorem PEqualNP.Outside.L_lib_7502 :
    ∀ {A : Type} [CommRing A] (E : A → ℝ) (m : ℕ) (e : Fin m → A),
      (∀ x y : A, E (x + y) = E x + E y) →
      (∀ q : A, 0 ≤ E (q * q)) →
      let P : A := Finset.univ.sum (fun i : Fin m => e i * e i)
      0 < E P →
      ∀ q : A, 0 ≤ E (P * (q * q)) / E P := by
  intro A _ E m e hAdd hSquare P hP q
  have hZero : E 0 = 0 := by
    have h := hAdd 0 0
    rw [add_zero] at h
    linarith
  let F : A →+ ℝ := ⟨⟨E, hZero⟩, hAdd⟩
  apply div_nonneg _ hP.le
  change 0 ≤ F ((Finset.univ.sum (fun i : Fin m => e i * e i)) * (q * q))
  rw [Finset.sum_mul, map_sum]
  apply Finset.sum_nonneg
  intro i _
  have hi : e i * e i * (q * q) = (e i * q) * (e i * q) := by ring
  rw [hi]
  exact hSquare (e i * q)
