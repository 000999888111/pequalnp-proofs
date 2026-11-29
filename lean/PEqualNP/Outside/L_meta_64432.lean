import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64432 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229575 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [14, 18]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
