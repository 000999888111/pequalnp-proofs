import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64964 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333121 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 17]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
