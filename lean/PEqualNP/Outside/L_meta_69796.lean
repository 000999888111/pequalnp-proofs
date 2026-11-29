import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69796 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7507040 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [6, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [14, 3]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
