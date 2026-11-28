import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55327 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297661 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [15, 13]⟩
  ], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
