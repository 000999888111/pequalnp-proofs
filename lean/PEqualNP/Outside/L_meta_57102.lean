import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57102 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181811 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [8, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 13]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
