import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64992 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366915 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [17, 16]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [19, 18]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
