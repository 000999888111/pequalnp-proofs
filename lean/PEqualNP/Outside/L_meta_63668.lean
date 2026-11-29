import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63668 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16166114 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [18, 11]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [21, 12]⟩, ⟨.and, [22, 17]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
