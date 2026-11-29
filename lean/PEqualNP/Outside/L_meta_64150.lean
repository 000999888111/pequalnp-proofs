import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64150 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126946 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [9, 4]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [16, 14]⟩, ⟨.or, [18, 0]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [20, 10]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
