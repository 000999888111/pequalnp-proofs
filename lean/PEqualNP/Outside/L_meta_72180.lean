import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72180 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22656355 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.or, [5, 16]⟩,
    ⟨.or, [12, 17]⟩,
    ⟨.or, [13, 18]⟩,
    ⟨.or, [19, 20]⟩
  ], 21⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
