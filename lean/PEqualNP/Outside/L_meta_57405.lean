import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57405 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2296887 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 14]⟩], 15⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
