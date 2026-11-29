import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62391 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8621153 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
