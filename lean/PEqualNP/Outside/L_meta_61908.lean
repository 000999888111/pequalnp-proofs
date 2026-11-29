import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61908 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5344321 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [13, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [15, 6]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [16, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
