import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58760 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274878010 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
