import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66932 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11848289465 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 9]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [19, 6]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [22, 16]⟩, ⟨.and, [10, 19]⟩, ⟨.or, [15, 24]⟩, ⟨.and, [25, 21]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [28, 23]⟩], 29⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
