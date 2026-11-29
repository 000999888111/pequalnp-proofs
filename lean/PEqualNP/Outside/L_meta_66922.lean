import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66922 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38719412395 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 11]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [4, 21]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [9, 19]⟩, ⟨.or, [7, 20]⟩, ⟨.and, [21, 27]⟩, ⟨.and, [12, 23]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [22, 26]⟩, ⟨.and, [30, 31]⟩, ⟨.or, [25, 32]⟩], 33⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
