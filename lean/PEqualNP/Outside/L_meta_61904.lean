import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61904 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5344289 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [14, 5]⟩], 15⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
