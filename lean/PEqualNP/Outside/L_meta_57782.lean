import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57782 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17048 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.not, [17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
