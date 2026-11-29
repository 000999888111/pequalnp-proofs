import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62728 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706594 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 15]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
