import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65190 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19442919 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 6]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [14, 19]⟩, ⟨.and, [18, 15]⟩, ⟨.or, [20, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
