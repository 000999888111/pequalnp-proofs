import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64256 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160739 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 17]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
