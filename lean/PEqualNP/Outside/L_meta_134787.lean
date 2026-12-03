import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_134787 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 10 ∧
  ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (17940314296352820424 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [14, 13]⟩], 15⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    fin_cases hg <;> exact ⟨by simp, by decide⟩
  · decide
  · decide
  · decide
