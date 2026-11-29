import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64644 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299107 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 9]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [16, 6]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [20, 19]⟩, ⟨.or, [21, 17]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
