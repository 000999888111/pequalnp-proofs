import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61758 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6459491 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
