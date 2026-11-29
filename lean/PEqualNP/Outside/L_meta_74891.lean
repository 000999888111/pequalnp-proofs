import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74891 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080807 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [9, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [16, 7]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [18, 5]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
