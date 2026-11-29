import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66614 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4363421105 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 6]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [18, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [20, 7]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [22, 14]⟩, ⟨.and, [21, 19]⟩, ⟨.or, [24, 23]⟩], 25⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
