import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59064 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274860988 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [14, 17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
