import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61898 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5343298 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 6]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [13, 6]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
