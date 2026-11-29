import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66504 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19030517271 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [18, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [23, 5]⟩, ⟨.or, [16, 23]⟩, ⟨.and, [19, 26]⟩, ⟨.and, [6, 25]⟩, ⟨.or, [28, 27]⟩, ⟨.or, [29, 24]⟩], 30⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
