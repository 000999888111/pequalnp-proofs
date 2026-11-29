import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64510 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291778 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [18, 3]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [20, 17]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
