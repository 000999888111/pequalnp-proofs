import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64790 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326790 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [19, 17]⟩, ⟨.or, [18, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
