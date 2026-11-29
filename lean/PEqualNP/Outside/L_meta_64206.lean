import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64206 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129091 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [15, 8]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
