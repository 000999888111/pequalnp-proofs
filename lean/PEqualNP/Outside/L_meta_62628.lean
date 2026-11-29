import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62628 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9671778 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [16, 0]⟩, ⟨.or, [11, 17]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [20, 15]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
