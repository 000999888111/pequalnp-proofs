import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57987 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181933 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
