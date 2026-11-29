import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64022 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17278115 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [9, 19]⟩, ⟨.or, [18, 16]⟩, ⟨.and, [20, 17]⟩, ⟨.or, [21, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
