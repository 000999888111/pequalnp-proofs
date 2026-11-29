import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65210 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444931 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [21, 2]⟩, ⟨.and, [20, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
