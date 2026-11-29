import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70106 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786977 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [17, 13]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
