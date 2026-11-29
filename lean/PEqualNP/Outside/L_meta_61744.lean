import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61744 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458368 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
