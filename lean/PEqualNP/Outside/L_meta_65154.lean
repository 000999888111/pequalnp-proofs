import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65154 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18399715 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [15, 12]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [17, 1]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [19, 18]⟩, ⟨.or, [16, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
