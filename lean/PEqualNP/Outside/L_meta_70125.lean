import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70125 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788064 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
