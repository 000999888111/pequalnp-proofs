import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64378 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193605 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 6]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [17, 15]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [13, 3]⟩, ⟨.and, [19, 16]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
