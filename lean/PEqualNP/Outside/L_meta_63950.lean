import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63950 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144993 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [9, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [12, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [20, 16]⟩, ⟨.or, [21, 10]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
