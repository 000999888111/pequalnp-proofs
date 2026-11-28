import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58342 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277057213 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.or, [11, 17]⟩
  ], 18⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
