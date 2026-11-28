import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57548 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6474814 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 13]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
