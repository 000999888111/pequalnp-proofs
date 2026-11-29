import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70081 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739458 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [16, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [18, 17]⟩, ⟨.and, [19, 14]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
