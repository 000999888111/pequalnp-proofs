import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62158 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55644748325 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 11]⟩,
      ⟨.or, [7, 12]⟩,
      ⟨.or, [8, 10]⟩,
      ⟨.or, [8, 12]⟩,
      ⟨.or, [9, 11]⟩,
      ⟨.or, [13, 14]⟩,
      ⟨.or, [9, 13]⟩,
      ⟨.or, [11, 14]⟩,
      ⟨.or, [10, 13]⟩,
      ⟨.and, [0, 15]⟩,
      ⟨.and, [1, 16]⟩,
      ⟨.and, [2, 17]⟩,
      ⟨.and, [3, 18]⟩,
      ⟨.and, [4, 19]⟩,
      ⟨.and, [5, 20]⟩,
      ⟨.or, [21, 22]⟩,
      ⟨.or, [23, 24]⟩,
      ⟨.or, [25, 26]⟩,
      ⟨.or, [27, 28]⟩,
      ⟨.or, [29, 30]⟩], 31⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have hj' : j < 20 := by simpa [C] using hj
    interval_cases j <;> simp_all [C, PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide
  · change ∀ i : Fin 6, ∀ j : Fin 6,
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 55644748325 (6 * i.val + j.val)
    decide +kernel
