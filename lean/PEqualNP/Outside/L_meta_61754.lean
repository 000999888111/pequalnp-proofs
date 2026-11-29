import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61754 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458465 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [3, 16]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [18, 17]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
