import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57680 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270715571 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
