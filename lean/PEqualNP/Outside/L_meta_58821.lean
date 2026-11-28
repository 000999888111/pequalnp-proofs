import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58821 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114582 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
