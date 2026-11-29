import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62411 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8624291 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [18, 16]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [20, 14]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
