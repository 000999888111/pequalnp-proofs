import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62106 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9146868785 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 4]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [12, 13]⟩,
      ⟨.or, [0, 1]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [7, 11]⟩,
      ⟨.and, [2, 17]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 19]⟩,
      ⟨.and, [5, 9]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [18, 20]⟩,
      ⟨.or, [22, 23]⟩, ⟨.or, [24, 21]⟩], 25⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have hj' : j < 14 := by simpa [C] using hj
    interval_cases j <;> simp_all [C, PEqualNP.MetaComplexity.NestedCover.gateAt] <;> omega
  · decide
  · change ∀ i : Fin 6, ∀ j : Fin 6,
      C.eval (PEqualNP.Represents.oneEach i j) = Nat.testBit 9146868785 (6 * i.val + j.val)
    decide +kernel
