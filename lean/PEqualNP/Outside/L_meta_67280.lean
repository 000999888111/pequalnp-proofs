import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_67280 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45705660696 (6 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [3, 9]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [13, 2]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [17, 16]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [19, 12]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [24, 23]⟩], 25⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
