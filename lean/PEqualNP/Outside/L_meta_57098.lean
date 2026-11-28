import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57098 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181555 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [11, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
