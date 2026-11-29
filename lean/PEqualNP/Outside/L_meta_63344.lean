import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63344 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15863905 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [16, 13]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [19, 18]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
