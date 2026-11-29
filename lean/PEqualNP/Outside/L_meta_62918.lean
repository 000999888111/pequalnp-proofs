import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62918 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789127 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [16, 1]⟩, ⟨.and, [17, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
