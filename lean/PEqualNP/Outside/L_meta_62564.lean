import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62564 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640066 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
