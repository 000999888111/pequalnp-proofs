import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74761 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983783 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [18, 11]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [19, 12]⟩, ⟨.or, [21, 20]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
