import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57477 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4361530 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
