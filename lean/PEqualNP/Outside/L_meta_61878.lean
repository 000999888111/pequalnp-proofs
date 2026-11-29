import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61878 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4329571 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [14, 13]⟩], 15⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
