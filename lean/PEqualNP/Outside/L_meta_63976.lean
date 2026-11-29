import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63976 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17147111 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 5]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [18, 17]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
