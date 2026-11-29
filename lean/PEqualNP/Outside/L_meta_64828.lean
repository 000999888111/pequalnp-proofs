import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64828 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327879 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [15, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [18, 14]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 17]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
