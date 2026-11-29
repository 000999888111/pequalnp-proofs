import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70328 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117536 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.and, [2, 7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.not, [18]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [14, 20]⟩,
    ⟨.not, [21]⟩,
    ⟨.and, [19, 22]⟩
  ], 23⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
