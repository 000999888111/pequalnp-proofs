import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57662 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682555 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
