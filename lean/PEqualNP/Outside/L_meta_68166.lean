import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68166 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51907425205 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 8]⟩,
      ⟨.or, [10, 11]⟩,
      ⟨.or, [7, 9]⟩,
      ⟨.or, [12, 13]⟩,
      ⟨.or, [8, 14]⟩,
      ⟨.or, [7, 12]⟩,
      ⟨.or, [6, 13]⟩,
      ⟨.or, [14, 18]⟩,
      ⟨.or, [10, 12]⟩,
      ⟨.and, [0, 15]⟩,
      ⟨.and, [1, 16]⟩,
      ⟨.and, [2, 17]⟩,
      ⟨.and, [3, 19]⟩,
      ⟨.and, [4, 20]⟩,
      ⟨.and, [5, 13]⟩,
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
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 51907425205 (6 * i.val + j.val)
    decide +kernel
