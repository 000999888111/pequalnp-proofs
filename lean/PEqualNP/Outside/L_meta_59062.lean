import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59062 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274860853 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
