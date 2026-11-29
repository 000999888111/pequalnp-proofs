import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66082 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20429229 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [17, 6]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [4, 20]⟩, ⟨.or, [19, 21]⟩, ⟨.and, [22, 18]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
