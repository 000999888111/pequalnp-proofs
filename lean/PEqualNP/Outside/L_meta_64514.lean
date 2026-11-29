import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64514 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291810 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [21, 3]⟩, ⟨.or, [22, 20]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
