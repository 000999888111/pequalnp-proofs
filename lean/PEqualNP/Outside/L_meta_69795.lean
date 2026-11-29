import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69795 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7507010 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [15, 5]⟩, ⟨.or, [16, 7]⟩, ⟨.and, [17, 14]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
