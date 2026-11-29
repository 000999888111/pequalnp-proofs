import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63222 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12952806 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 7]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [17, 16]⟩, ⟨.and, [18, 13]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
