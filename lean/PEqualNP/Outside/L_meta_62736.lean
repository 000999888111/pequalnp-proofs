import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62736 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706659 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [15, 7]⟩, ⟨.and, [17, 13]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [20, 16]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
