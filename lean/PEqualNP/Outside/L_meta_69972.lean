import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69972 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9668673 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
