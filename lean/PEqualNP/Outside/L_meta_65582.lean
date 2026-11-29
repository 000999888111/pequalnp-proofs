import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65582 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20360417 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [11, 18]⟩, ⟨.or, [16, 19]⟩], 20⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
