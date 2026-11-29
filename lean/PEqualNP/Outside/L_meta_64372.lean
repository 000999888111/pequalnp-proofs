import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64372 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193602 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [15, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [18, 13]⟩, ⟨.and, [19, 12]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
