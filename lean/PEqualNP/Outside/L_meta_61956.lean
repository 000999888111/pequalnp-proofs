import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61956 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458467 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
