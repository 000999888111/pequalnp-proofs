import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57356 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197436 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [16, 10]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
