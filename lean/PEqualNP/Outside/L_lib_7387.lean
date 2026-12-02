import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7387 : (¬ (∃ (n : ℕ) (cs : Fin n → ZMod 4 → Fin 3),
  0 < n ∧
  (∀ k : Fin n, ∀ i : ZMod 4, cs k i ≠ cs k (i + 1)) ∧
  (∀ i : ZMod 4,
    (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
  (∀ i j : ZMod 4, i ≠ j →
    (Finset.univ : Finset (Fin n)).sum (fun k =>
      (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
      (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0))) := by
  rintro ⟨n, cs, hn, _, _, hPair⟩
  have hc := hPair 0 2 (by decide)
  have he (k : Fin n) :
      (if cs k ((0 : ZMod 4) - 1) = cs k ((0 : ZMod 4) + 1) then (1 : ℤ) else -1) *
      (if cs k ((2 : ZMod 4) - 1) = cs k ((2 : ZMod 4) + 1) then (1 : ℤ) else -1) = 1 := by
    have e₁ : (0 : ZMod 4) - 1 = 3 := by decide
    have e₂ : (0 : ZMod 4) + 1 = 1 := by decide
    have e₃ : (2 : ZMod 4) - 1 = 1 := by decide
    have e₄ : (2 : ZMod 4) + 1 = 3 := by decide
    rw [e₁, e₂, e₃, e₄]
    by_cases h : cs k 3 = cs k 1
    · rw [if_pos h, if_pos h.symm]
      decide
    · have h' : cs k 1 ≠ cs k 3 := fun e => h e.symm
      rw [if_neg h, if_neg h']
      decide
  simp_rw [he] at hc
  simp at hc
  omega
