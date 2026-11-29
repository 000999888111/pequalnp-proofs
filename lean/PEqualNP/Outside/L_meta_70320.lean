import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70320 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999335 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [16, 14]⟩, ⟨.not, [17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
