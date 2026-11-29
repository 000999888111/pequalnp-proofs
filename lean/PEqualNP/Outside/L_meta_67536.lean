import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67536 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4074549178 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [10, 11]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 19]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 21]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [23, 18]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 22]⟩], 26⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
