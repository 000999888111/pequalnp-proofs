import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62036 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25763534940 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [11, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [17, 14]⟩, ⟨.and, [18, 13]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [20, 4]⟩, ⟨.or, [1, 21]⟩, ⟨.and, [23, 12]⟩, ⟨.or, [23, 9]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [24, 16]⟩, ⟨.and, [27, 25]⟩, ⟨.or, [26, 28]⟩], 29⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
