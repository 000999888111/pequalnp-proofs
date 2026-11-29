import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64200 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18128102 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [17, 15]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [18, 13]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
