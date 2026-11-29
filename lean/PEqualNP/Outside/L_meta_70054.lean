import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70054 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706726 (5 * i.val + j.val)) C) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 2]⟩,
      ⟨.or, [4, 10]⟩,
      ⟨.and, [5, 11]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.or, [0, 10]⟩,
      ⟨.and, [13, 14]⟩,
      ⟨.or, [3, 4]⟩,
      ⟨.and, [8, 16]⟩,
      ⟨.or, [12, 15]⟩,
      ⟨.or, [18, 17]⟩], 19⟩
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · intro j hj i hi
    change j < 10 at hj
    interval_cases j <;>
      simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt, witness,
        List.getD_eq_getElem?_getD] <;> omega
