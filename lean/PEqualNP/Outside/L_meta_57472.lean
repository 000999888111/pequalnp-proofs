import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57472 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4345406 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
