import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58147 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6408630 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
