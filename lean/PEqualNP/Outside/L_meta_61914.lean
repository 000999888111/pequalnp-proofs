import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61914 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5344353 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [14, 13]⟩], 15⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
