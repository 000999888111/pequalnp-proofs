import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59177 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649662 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
