import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65832 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20419713 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [16, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [12, 18]⟩, ⟨.and, [19, 17]⟩, ⟨.or, [20, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
