import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64910 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332103 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 6]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [14, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [13, 18]⟩, ⟨.and, [19, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [3, 19]⟩, ⟨.and, [22, 21]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
