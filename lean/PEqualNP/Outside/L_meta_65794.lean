import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65794 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395428 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [18, 6]⟩, ⟨.or, [19, 17]⟩, ⟨.and, [20, 16]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
