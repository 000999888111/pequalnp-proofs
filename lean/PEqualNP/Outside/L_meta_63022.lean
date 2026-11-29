import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63022 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770020 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [15, 11]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [12, 18]⟩, ⟨.and, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
