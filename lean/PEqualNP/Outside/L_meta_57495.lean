import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57495 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6374835 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 11]⟩], 16⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
