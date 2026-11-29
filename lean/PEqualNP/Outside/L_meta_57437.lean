import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57437 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4310947 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 14]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
