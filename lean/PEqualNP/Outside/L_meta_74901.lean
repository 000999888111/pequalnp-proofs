import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74901 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080995 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [13, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.not, [13]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [18, 16]⟩, ⟨.or, [19, 11]⟩, ⟨.or, [20, 15]⟩, ⟨.or, [21, 2]⟩, ⟨.and, [22, 23]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
