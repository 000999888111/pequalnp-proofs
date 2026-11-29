import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62792 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739362 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [14, 6]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [17, 13]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
