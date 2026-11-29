import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65264 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446945 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 6]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [17, 2]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [20, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
