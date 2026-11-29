import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64946 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332902 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 7]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [18, 3]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [20, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
