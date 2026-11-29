import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65334 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19448293 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [17, 13]⟩, ⟨.or, [16, 2]⟩, ⟨.or, [19, 7]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [22, 18]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
