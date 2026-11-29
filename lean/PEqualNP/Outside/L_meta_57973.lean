import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57973 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181040 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
