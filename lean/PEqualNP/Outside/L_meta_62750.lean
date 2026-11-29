import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62750 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706723 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
