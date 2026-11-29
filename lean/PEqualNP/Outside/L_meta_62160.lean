import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62160 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46536603229 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 10]⟩,
      ⟨.or, [8, 12]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.or, [9, 13]⟩,
      ⟨.or, [9, 12]⟩,
      ⟨.or, [7, 11]⟩,
      ⟨.or, [12, 17]⟩,
      ⟨.or, [9, 11]⟩,
      ⟨.or, [14, 19]⟩,
      ⟨.and, [0, 15]⟩,
      ⟨.and, [1, 16]⟩,
      ⟨.and, [2, 14]⟩,
      ⟨.and, [3, 18]⟩,
      ⟨.and, [4, 13]⟩,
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
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 46536603229 (6 * i.val + j.val)
    decide +kernel
