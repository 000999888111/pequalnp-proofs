import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398406 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 5]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [18, 13]⟩, ⟨.and, [17, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
