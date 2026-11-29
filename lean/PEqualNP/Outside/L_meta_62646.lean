import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62646 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672802 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
