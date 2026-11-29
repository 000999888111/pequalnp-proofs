import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65494 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356290 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [16, 1]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [17, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [20, 19]⟩, ⟨.or, [18, 10]⟩, ⟨.or, [22, 15]⟩, ⟨.and, [21, 23]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
