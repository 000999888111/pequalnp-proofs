import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63510 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030785 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 8]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [3, 17]⟩, ⟨.and, [19, 12]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
