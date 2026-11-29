import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63078 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803809 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 0]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 2]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
