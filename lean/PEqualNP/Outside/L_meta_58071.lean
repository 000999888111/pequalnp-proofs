import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58071 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4310714 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [15, 10]⟩, ⟨.not, [14]⟩, ⟨.and, [16, 17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
