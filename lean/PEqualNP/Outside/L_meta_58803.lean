import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58803 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279121725 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [16, 14]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
