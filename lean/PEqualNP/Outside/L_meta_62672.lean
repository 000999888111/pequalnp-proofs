import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62672 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673793 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [16, 6]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [18, 15]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
