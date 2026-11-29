import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64676 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18320449 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [13, 5]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [16, 6]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [18, 14]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
