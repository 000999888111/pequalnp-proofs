import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65398 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290757 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 12]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [19, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 18]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
