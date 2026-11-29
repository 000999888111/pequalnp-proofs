import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75074 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33000545 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.not, [0]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [16, 13]⟩, ⟨.or, [17, 5]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
