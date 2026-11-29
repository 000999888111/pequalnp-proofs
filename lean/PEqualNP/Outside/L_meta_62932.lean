import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62932 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790118 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [4, 17]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
