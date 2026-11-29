import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57787 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17076 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [6, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [14, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
