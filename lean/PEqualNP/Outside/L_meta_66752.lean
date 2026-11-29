import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66752 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8307758245 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [14, 2]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [19, 9]⟩, ⟨.or, [19, 12]⟩, ⟨.and, [20, 3]⟩, ⟨.and, [21, 5]⟩, ⟨.and, [20, 4]⟩, ⟨.or, [24, 18]⟩, ⟨.or, [25, 16]⟩, ⟨.or, [23, 17]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [28, 22]⟩], 29⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
