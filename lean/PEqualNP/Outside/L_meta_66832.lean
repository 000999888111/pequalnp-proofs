import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66832 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25416779179 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 1]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [14, 6]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [19, 10]⟩, ⟨.or, [18, 2]⟩, ⟨.and, [21, 17]⟩, ⟨.and, [20, 21]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [22, 16]⟩, ⟨.and, [25, 15]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
