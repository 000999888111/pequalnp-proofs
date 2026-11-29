import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69066 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53659384614 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [13, 2]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [18, 0]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [6, 16]⟩, ⟨.and, [7, 14]⟩, ⟨.and, [8, 15]⟩, ⟨.and, [9, 18]⟩, ⟨.and, [10, 17]⟩, ⟨.and, [11, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
