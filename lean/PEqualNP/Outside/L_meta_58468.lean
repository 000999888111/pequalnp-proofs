import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58468 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180273 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [13, 7]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 16]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
