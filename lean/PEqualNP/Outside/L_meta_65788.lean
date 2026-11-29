import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65788 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395425 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 8]⟩, ⟨.and, [20, 16]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
