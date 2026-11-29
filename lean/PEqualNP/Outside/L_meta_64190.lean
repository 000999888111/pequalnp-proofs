import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64190 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18128067 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [17, 11]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [19, 18]⟩, ⟨.and, [20, 3]⟩, ⟨.or, [21, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
