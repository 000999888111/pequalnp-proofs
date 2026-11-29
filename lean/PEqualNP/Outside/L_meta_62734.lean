import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62734 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706627 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
