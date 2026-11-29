import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62020 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49279099603 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 9]⟩,
      ⟨.or, [7, 10]⟩,
      ⟨.or, [8, 11]⟩,
      ⟨.or, [6, 13]⟩,
      ⟨.or, [7, 12]⟩,
      ⟨.or, [13, 14]⟩,
      ⟨.or, [10, 11]⟩,
      ⟨.or, [12, 18]⟩,
      ⟨.or, [12, 14]⟩,
      ⟨.and, [0, 15]⟩,
      ⟨.and, [1, 16]⟩,
      ⟨.and, [2, 17]⟩,
      ⟨.and, [3, 10]⟩,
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
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 49279099603 (6 * i.val + j.val)
    decide +kernel
