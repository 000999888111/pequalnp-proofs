import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63396 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15962211 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 5]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
