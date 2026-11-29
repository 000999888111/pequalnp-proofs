import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63418 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15965281 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
