import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62636 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672768 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [17, 15]⟩, ⟨.and, [18, 16]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
