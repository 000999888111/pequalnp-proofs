import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63626 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096481 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 14]⟩, ⟨.or, [18, 5]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
