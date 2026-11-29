import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63350 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895584 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [17, 12]⟩, ⟨.and, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
