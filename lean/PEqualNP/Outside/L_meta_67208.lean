import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67208 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6885395734 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [7, 8]⟩,
      ⟨.or, [8, 11]⟩,
      ⟨.or, [9, 10]⟩,
      ⟨.or, [10, 12]⟩,
      ⟨.or, [10, 13]⟩,
      ⟨.or, [9, 13]⟩,
      ⟨.or, [6, 14]⟩,
      ⟨.or, [7, 14]⟩,
      ⟨.and, [0, 15]⟩,
      ⟨.and, [1, 16]⟩,
      ⟨.and, [2, 17]⟩,
      ⟨.and, [3, 18]⟩,
      ⟨.and, [4, 19]⟩,
      ⟨.and, [5, 12]⟩,
      ⟨.or, [20, 21]⟩,
      ⟨.or, [22, 23]⟩,
      ⟨.or, [24, 25]⟩,
      ⟨.or, [26, 27]⟩,
      ⟨.or, [28, 29]⟩], 30⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have hj' : j < 19 := by simpa [C] using hj
    interval_cases j <;> simp_all [C, PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide
  · change ∀ i : Fin 6, ∀ j : Fin 6,
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 6885395734 (6 * i.val + j.val)
    decide +kernel
