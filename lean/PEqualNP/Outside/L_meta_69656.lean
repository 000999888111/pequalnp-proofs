import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69656 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10172470455 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 16]⟩, ⟨.and, [7, 17]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [19, 3]⟩, ⟨.and, [10, 20]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [22, 0]⟩, ⟨.and, [8, 23]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [25, 4]⟩, ⟨.and, [9, 26]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [28, 18]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
