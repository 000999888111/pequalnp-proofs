import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70009 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672899 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 7]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [16, 12]⟩, ⟨.or, [17, 6]⟩, ⟨.or, [19, 10]⟩, ⟨.and, [18, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
