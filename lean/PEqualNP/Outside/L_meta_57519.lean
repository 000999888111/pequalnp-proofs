import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57519 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6408371 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
