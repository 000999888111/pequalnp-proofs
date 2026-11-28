import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57810 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2113978 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [4,5]⟩, ⟨.or, [1,2]⟩, ⟨.or, [3,7]⟩, ⟨.or, [6,8]⟩,
    ⟨.and, [0,2]⟩, ⟨.not, [10]⟩, ⟨.and, [9,11]⟩, ⟨.and, [3,7]⟩,
    ⟨.not, [13]⟩, ⟨.and, [12,14]⟩, ⟨.not, [6]⟩, ⟨.or, [0,16]⟩,
    ⟨.and, [15,17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
