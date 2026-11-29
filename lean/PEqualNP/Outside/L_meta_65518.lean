import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65518 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358308 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [1, 17]⟩, ⟨.and, [19, 18]⟩, ⟨.or, [20, 16]⟩, ⟨.or, [21, 11]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
