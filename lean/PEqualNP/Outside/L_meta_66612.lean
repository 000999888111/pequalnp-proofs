import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66612 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64336484495 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 9]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [19, 7]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [21, 12]⟩, ⟨.and, [3, 19]⟩, ⟨.and, [23, 20]⟩, ⟨.or, [25, 17]⟩, ⟨.or, [24, 22]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [27, 26]⟩, ⟨.and, [28, 18]⟩, ⟨.or, [30, 29]⟩], 31⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
