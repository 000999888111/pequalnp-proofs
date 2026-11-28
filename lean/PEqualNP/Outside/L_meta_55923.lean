import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55923 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584245 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
