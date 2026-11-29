import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68094 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60089065446 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [7, 17]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [20, 11]⟩, ⟨.or, [21, 13]⟩, ⟨.or, [22, 16]⟩, ⟨.or, [23, 18]⟩, ⟨.or, [24, 19]⟩], 25⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
