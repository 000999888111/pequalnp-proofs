import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58550 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214584 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [8, 14]⟩, ⟨.not, [16]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
