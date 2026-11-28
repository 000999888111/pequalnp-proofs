import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57434 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4310715 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [2]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 8]⟩, ⟨.and, [13, 9]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
