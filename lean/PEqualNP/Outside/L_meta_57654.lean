import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57654 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270651199 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
