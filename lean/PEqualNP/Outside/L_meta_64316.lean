import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64316 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162919 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 8]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [18, 17]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
