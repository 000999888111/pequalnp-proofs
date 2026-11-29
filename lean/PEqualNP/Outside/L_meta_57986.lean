import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57986 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181806 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [8, 15]⟩, ⟨.not, [16]⟩, ⟨.and, [12, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
