import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67202 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46278965471 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 7]⟩,
      ⟨.or, [8, 9]⟩,
      ⟨.or, [10, 13]⟩,
      ⟨.or, [11, 12]⟩,
      ⟨.or, [12, 14]⟩,
      ⟨.or, [12, 13]⟩,
      ⟨.or, [7, 8]⟩,
      ⟨.or, [9, 15]⟩,
      ⟨.and, [0, 16]⟩,
      ⟨.and, [1, 15]⟩,
      ⟨.and, [2, 17]⟩,
      ⟨.and, [3, 14]⟩,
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
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 46278965471 (6 * i.val + j.val)
    decide +kernel
