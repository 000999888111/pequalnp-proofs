import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64654 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299175 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [16, 13]⟩, ⟨.and, [0, 17]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
