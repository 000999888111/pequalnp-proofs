import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70117 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787972 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
