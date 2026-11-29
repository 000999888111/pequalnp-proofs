import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66468 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60686798972 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 4]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [17, 0]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [19, 2]⟩, ⟨.or, [20, 10]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [14, 22]⟩, ⟨.or, [24, 11]⟩, ⟨.or, [25, 3]⟩, ⟨.and, [16, 13]⟩, ⟨.and, [26, 23]⟩, ⟨.or, [28, 27]⟩], 29⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
