import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65898 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423844 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [20, 19]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [22, 17]⟩, ⟨.or, [23, 18]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
