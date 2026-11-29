import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69124 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18086292963 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [8, 13]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [10, 19]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [21, 3]⟩, ⟨.and, [6, 22]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [24, 18]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 23]⟩], 27⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
