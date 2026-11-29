import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65038 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397282 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
