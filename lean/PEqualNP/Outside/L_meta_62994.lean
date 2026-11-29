import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62994 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768960 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [19, 18]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
