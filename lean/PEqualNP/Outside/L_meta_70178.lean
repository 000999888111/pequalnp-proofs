import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70178 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768963 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 7]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [16, 0]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [18, 1]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [6, 19]⟩, ⟨.and, [20, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
