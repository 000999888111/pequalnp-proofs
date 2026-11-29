import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70249 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836647 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
