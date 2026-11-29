import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64592 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295013 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [13, 0]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [15, 1]⟩, ⟨.or, [16, 14]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [4, 17]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 20]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
