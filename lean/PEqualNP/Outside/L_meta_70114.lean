import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70114 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787939 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [12, 8]⟩, ⟨.not, [3]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [18, 16]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
