import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65860 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20421729 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [18, 10]⟩, ⟨.or, [17, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
