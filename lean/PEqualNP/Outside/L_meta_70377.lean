import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70377 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15962243 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.not, [9]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
