import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69860 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8555619 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
