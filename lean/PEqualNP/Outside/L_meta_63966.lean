import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63966 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17145060 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [3, 8]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [15, 0]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [7, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
