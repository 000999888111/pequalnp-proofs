import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61950 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458433 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 7]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [15, 3]⟩, ⟨.and, [16, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
