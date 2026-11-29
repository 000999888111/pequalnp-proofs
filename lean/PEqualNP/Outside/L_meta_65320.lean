import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65320 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447277 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [17, 8]⟩, ⟨.or, [18, 11]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [20, 19]⟩, ⟨.or, [21, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
