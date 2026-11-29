import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70307 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999234 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 8]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [3, 16]⟩, ⟨.or, [18, 11]⟩, ⟨.or, [20, 17]⟩, ⟨.and, [19, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
