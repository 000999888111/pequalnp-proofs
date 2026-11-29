import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64794 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326822 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [16, 11]⟩, ⟨.and, [18, 15]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
