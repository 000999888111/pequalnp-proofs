import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65148 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18399591 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [16, 1]⟩, ⟨.and, [19, 18]⟩, ⟨.or, [20, 17]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
