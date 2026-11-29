import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69951 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9639011 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [13, 5]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [17, 14]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [19, 16]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
