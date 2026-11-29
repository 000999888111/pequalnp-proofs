import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66704 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 581342146 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [23, 22]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
