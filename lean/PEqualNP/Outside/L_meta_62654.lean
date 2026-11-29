import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62654 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672867 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [17, 0]⟩, ⟨.and, [18, 6]⟩, ⟨.or, [19, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [21, 20]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
