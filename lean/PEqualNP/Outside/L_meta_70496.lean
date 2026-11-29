import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70496 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16097508 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [1, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [7, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [18, 16]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
