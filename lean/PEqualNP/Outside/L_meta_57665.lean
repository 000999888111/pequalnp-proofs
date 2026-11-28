import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57665 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682807 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [15, 14]⟩, ⟨.not, [16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
