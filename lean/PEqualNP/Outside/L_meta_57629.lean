import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57629 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584766 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
