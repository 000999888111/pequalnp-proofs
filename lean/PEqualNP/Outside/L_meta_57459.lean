import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57459 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4312764 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [11, 1]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 10]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
