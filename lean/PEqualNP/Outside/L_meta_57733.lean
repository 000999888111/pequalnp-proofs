import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57733 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279070895 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [14]⟩, ⟨.and, [16, 15]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
