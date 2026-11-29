import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_61820 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247169 (5 * i.val + j.val)) C) := by
  let C : Circuit :=
    ⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.and, [5, 10]⟩,
      ⟨.and, [6, 11]⟩, ⟨.or, [12, 13]⟩], 14⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, C]
  · intro j hj
    change j < 5 at hj
    interval_cases j <;> decide
  · decide
  · decide
