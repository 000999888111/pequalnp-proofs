import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59020 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650046 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [15]⟩, ⟨.or, [0, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [12, 19]⟩], 20⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
