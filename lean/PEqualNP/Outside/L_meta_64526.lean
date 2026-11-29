import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64526 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291906 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [18, 5]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 13]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
