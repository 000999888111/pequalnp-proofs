import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70364 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15930465 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [5, 15]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 19]⟩], 20⟩
  refine ⟨C, ?_, ?_, by decide, by decide⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · intro j hj
    change j < 11 at hj
    interval_cases j <;>
      simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt]
