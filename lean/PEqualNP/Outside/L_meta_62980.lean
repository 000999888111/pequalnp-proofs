import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62980 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768896 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [14, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [17, 16]⟩, ⟨.or, [18, 15]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
