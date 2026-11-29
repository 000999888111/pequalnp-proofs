import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64028 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17278247 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [14, 17]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [20, 11]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
