import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62588 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9668673 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [15, 6]⟩, ⟨.and, [17, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
