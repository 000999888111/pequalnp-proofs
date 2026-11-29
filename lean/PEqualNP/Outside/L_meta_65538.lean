import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65538 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358372 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [17, 13]⟩, ⟨.or, [19, 16]⟩, ⟨.and, [18, 10]⟩, ⟨.or, [20, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
