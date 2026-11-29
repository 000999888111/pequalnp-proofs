import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70095 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740519 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [15, 9]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 14]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
