import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64414 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229441 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [18, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
