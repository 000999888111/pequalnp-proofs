import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64396 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18194661 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [17, 7]⟩, ⟨.and, [16, 13]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [12, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
