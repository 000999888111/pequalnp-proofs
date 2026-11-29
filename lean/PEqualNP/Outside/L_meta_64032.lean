import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64032 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17280229 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [16, 7]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [8, 15]⟩, ⟨.and, [19, 12]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [22, 21]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
