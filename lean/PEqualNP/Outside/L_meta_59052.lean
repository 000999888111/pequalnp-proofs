import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59052 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716090 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [17]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [18, 19]⟩], 20⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
