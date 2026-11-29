import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68492 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46636121104 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [19, 4]⟩, ⟨.and, [20, 10]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [22, 12]⟩, ⟨.and, [23, 11]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [25, 18]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    simp at hj
    interval_cases j <;> simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide +kernel
