import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65198 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444833 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [16, 2]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [17, 12]⟩, ⟨.or, [18, 13]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
