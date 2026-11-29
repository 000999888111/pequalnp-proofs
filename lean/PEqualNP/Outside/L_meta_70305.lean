import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70305 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999202 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [10, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [19, 3]⟩, ⟨.and, [20, 18]⟩, ⟨.or, [21, 16]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
