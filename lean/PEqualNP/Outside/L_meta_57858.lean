import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57858 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147639 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [0,6]⟩, ⟨.or, [2,4]⟩, ⟨.and, [1,8]⟩,
    ⟨.or, [7,9]⟩, ⟨.or, [4,5]⟩, ⟨.or, [0,1]⟩, ⟨.or, [11,12]⟩,
    ⟨.not, [13]⟩, ⟨.or, [10,14]⟩], 15⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
