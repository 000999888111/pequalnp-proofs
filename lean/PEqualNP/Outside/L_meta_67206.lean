import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67206 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41513590964 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [7, 11]⟩,
      ⟨.or, [8, 10]⟩,
      ⟨.or, [11, 13]⟩,
      ⟨.or, [10, 12]⟩,
      ⟨.or, [6, 9]⟩,
      ⟨.or, [10, 16]⟩,
      ⟨.or, [9, 12]⟩,
      ⟨.or, [8, 12]⟩,
      ⟨.and, [0, 14]⟩,
      ⟨.and, [1, 7]⟩,
      ⟨.and, [2, 15]⟩,
      ⟨.and, [3, 17]⟩,
      ⟨.and, [4, 18]⟩,
      ⟨.and, [5, 19]⟩,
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
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 41513590964 (6 * i.val + j.val)
    decide +kernel
