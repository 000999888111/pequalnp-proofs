import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63884 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079393 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [16, 6]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [18, 3]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
