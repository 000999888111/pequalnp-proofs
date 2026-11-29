import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_72823 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21579243 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 20]⟩], 24⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
