import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63180 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950627 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
