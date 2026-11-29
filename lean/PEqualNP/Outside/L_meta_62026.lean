import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62026 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41262833050 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [9, 10]⟩,
      ⟨.or, [12, 7]⟩,
      ⟨.or, [13, 6]⟩,
      ⟨.or, [6, 8]⟩,
      ⟨.or, [15, 9]⟩,
      ⟨.or, [16, 10]⟩,
      ⟨.or, [7, 8]⟩,
      ⟨.or, [18, 11]⟩,
      ⟨.or, [19, 10]⟩,
      ⟨.and, [0, 13]⟩,
      ⟨.and, [1, 20]⟩,
      ⟨.and, [2, 16]⟩,
      ⟨.and, [3, 17]⟩,
      ⟨.and, [4, 14]⟩,
      ⟨.and, [5, 19]⟩,
      ⟨.or, [21, 22]⟩,
      ⟨.or, [23, 24]⟩,
      ⟨.or, [25, 26]⟩,
      ⟨.or, [27, 28]⟩,
      ⟨.or, [30, 29]⟩], 31⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have hj' : j < 20 := by simpa [C] using hj
    interval_cases j <;> simp_all [C, PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide
  · change ∀ i : Fin 6, ∀ j : Fin 6,
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 41262833050 (6 * i.val + j.val)
    decide +kernel
