import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64040 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17284323 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [19, 12]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
