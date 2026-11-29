import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62906 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789088 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 7]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 14]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
