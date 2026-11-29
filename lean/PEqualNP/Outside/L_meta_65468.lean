import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65468 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20355266 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [17, 11]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
