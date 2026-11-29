import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67910 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1200486503 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 3]⟩,
      ⟨.or, [2, 4]⟩,
      ⟨.or, [12, 1]⟩,
      ⟨.or, [12, 13]⟩,
      ⟨.or, [0, 13]⟩,
      ⟨.or, [9, 10]⟩,
      ⟨.and, [14, 11]⟩,
      ⟨.and, [15, 7]⟩,
      ⟨.and, [16, 8]⟩,
      ⟨.and, [2, 17]⟩,
      ⟨.or, [18, 19]⟩,
      ⟨.or, [20, 21]⟩,
      ⟨.or, [22, 23]⟩,
      ⟨.or, [24, 6]⟩], 25⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have hj' : j < 14 := by simpa [C] using hj
    interval_cases j <;> simp_all [C, PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide
  · change ∀ i : Fin 6, ∀ j : Fin 6,
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 1200486503 (6 * i.val + j.val)
    decide +kernel
