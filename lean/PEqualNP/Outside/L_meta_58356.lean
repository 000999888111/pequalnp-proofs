import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58356 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104831 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [0, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
