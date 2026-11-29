import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65406 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290789 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [17, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
