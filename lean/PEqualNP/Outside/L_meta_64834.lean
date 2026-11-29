import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64834 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18328803 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [6, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [20, 19]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
