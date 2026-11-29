import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57464 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344251 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
