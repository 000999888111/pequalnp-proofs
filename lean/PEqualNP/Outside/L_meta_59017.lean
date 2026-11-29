import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59017 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649898 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [13, 14]⟩], 15⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
