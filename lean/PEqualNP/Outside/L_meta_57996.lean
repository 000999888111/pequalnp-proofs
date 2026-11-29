import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57996 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182207 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
