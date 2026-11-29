import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67380 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64497338514 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 5]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [16, 15]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [19, 3]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [17, 22]⟩, ⟨.or, [23, 18]⟩, ⟨.and, [21, 20]⟩, ⟨.or, [25, 14]⟩, ⟨.or, [26, 24]⟩], 27⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
