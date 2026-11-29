import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64802 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327747 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [16, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [20, 14]⟩, ⟨.or, [19, 13]⟩, ⟨.or, [21, 18]⟩, ⟨.and, [23, 22]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
