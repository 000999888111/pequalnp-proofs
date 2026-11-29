import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64716 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323649 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 8]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [17, 3]⟩, ⟨.and, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
