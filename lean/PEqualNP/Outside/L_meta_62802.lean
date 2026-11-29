import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62802 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739456 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
