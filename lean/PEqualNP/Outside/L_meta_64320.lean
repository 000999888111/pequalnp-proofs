import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64320 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162983 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [20, 19]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
