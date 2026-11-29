import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69923 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9604161 (5 * i.val + j.val)) C) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [1]⟩,
      ⟨.and, [10, 5]⟩,
      ⟨.or, [1, 2]⟩,
      ⟨.and, [12, 6]⟩,
      ⟨.and, [3, 7]⟩,
      ⟨.and, [4, 8]⟩,
      ⟨.or, [11, 13]⟩,
      ⟨.or, [14, 15]⟩,
      ⟨.or, [16, 17]⟩], 18⟩
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · intro j hj i hi
    change j < 9 at hj
    interval_cases j <;>
      simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt, witness,
        List.getD_eq_getElem?_getD] <;> omega
