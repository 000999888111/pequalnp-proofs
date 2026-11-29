import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64712 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323587 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [15, 2]⟩, ⟨.and, [17, 13]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [20, 16]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
