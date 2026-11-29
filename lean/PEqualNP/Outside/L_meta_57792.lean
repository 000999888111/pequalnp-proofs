import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57792 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (20025 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
