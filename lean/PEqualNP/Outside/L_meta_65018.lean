import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65018 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18394338 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 5]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [17, 2]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [20, 16]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
