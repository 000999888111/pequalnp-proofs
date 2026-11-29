import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_80708 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42393107881 (6 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [19, 8]⟩, ⟨.or, [20, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [22, 9]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [0, 16]⟩, ⟨.and, [4, 24]⟩, ⟨.and, [12, 21]⟩, ⟨.and, [14, 18]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [30, 27]⟩, ⟨.or, [31, 28]⟩, ⟨.or, [32, 29]⟩], 33⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
