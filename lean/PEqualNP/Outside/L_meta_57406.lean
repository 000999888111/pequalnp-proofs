import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57406 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297011 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 14]⟩], 15⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
