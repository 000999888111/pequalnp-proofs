import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58059 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2313789 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 9]⟩,
    ⟨.and, [6, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
