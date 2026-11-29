import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63654 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133347 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [15, 12]⟩, ⟨.and, [16, 13]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
