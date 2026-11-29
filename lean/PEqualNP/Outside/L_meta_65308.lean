import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65308 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447265 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [18, 13]⟩, ⟨.or, [19, 17]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
