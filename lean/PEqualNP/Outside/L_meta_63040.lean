import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63040 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771009 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [14, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [19, 18]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
