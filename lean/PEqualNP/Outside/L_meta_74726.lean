import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74726 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983521 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.not, [9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
