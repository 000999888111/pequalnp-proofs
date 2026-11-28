import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58055 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297533 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [14, 13]⟩
  ], 18⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
