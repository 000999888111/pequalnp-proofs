import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64570 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294022 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [19, 18]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
