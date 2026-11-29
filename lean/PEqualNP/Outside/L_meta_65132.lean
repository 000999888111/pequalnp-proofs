import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65132 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398670 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [16, 13]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [19, 18]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
