import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64252 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160705 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 2]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [16, 2]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [19, 11]⟩, ⟨.or, [20, 14]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
