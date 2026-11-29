import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58994 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551996 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [17]⟩, ⟨.and, [16, 12]⟩, ⟨.or, [19, 18]⟩], 20⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
