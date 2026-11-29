import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61748 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458401 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
