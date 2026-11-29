import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65552 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359362 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [14, 1]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [16, 3]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [6, 16]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [22, 21]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
