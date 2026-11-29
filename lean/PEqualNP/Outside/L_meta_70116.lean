import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787971 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 8]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [7, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
