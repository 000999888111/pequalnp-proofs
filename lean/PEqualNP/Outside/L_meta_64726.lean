import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64726 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324545 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [3, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [13, 2]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 17]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [20, 18]⟩, ⟨.and, [21, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
