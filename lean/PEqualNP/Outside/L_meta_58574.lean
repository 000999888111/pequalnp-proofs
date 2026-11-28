import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58574 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2313790 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [12, 17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
