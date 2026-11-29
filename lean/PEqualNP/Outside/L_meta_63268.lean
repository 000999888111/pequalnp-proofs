import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63268 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999298 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [18, 14]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [21, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
