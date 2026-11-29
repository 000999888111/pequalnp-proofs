import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63664 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16166112 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [6, 19]⟩, ⟨.or, [18, 20]⟩, ⟨.and, [21, 14]⟩, ⟨.or, [22, 16]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
