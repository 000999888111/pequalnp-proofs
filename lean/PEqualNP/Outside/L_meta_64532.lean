import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64532 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291937 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 8]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [18, 14]⟩, ⟨.or, [19, 17]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
