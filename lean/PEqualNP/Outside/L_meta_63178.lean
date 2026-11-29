import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63178 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950625 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [16, 6]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [19, 13]⟩, ⟨.and, [20, 18]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
