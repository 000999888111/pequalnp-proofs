import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64558 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293958 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [17, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
