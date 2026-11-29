import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62872 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787939 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [7, 2]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [19, 17]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
