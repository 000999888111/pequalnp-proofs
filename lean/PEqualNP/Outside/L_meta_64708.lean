import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64708 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323555 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [18, 3]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [21, 14]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
