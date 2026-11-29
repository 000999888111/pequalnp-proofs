import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64492 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18290785 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [16, 12]⟩, ⟨.and, [5, 18]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [21, 20]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
