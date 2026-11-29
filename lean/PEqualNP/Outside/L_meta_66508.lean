import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66508 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60026977904 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [18, 2]⟩, ⟨.and, [9, 19]⟩, ⟨.or, [18, 0]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [10, 22]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [24, 17]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 23]⟩], 27⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
