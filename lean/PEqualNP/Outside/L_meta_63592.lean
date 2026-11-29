import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63592 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065831 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.or, [20, 21]⟩
  ], 22⟩, ?_, by decide, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.Represents.Represents
    decide +kernel
