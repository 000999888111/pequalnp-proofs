import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65240 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19445127 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 20]⟩], 24⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
