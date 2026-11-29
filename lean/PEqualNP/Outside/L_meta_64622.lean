import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64622 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18298215 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [17, 16]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [18, 4]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
