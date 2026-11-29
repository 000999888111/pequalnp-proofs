import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58795 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279070881 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [14, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [18, 15]⟩], 19⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
