import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58667 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549438 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
