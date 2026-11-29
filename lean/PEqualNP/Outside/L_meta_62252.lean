import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62252 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7541859 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [4, 17]⟩, ⟨.or, [16, 3]⟩, ⟨.and, [19, 18]⟩, ⟨.or, [20, 15]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
