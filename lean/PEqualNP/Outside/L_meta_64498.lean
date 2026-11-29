import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64498 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18290819 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [19, 17]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 16]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
