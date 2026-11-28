import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58804 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279121726 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [17, 15]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
