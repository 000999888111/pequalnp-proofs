import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58661 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (12799160 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
