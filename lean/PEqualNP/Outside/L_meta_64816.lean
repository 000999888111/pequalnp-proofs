import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64816 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327780 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 18]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
