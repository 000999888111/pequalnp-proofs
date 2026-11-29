import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70318 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999331 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [16, 2]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [17, 13]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
