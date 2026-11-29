import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64344 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193474 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [6, 17]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
