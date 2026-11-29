import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57715 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877369 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
