import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72933 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612014 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [17, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [22, 13]⟩, ⟨.or, [23, 21]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
