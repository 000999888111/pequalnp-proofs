import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62722 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706561 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
