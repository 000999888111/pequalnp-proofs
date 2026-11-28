import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57133 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182462 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 13]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
