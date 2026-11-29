import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69769 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7440416 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.and, [4, 7]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
