import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63778 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16232807 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [17, 15]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [19, 16]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
