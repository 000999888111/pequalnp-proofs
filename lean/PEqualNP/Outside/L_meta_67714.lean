import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67714 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64223888905 (6 * i.val + j.val)) C) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 9]⟩,
      ⟨.or, [9, 10]⟩,
      ⟨.or, [8, 11]⟩,
      ⟨.or, [14, 9]⟩,
      ⟨.or, [14, 10]⟩,
      ⟨.or, [12, 7]⟩,
      ⟨.or, [17, 10]⟩,
      ⟨.or, [18, 11]⟩,
      ⟨.and, [0, 12]⟩,
      ⟨.and, [1, 13]⟩,
      ⟨.and, [2, 15]⟩,
      ⟨.and, [3, 7]⟩,
      ⟨.and, [4, 16]⟩,
      ⟨.and, [5, 19]⟩,
      ⟨.or, [20, 21]⟩,
      ⟨.or, [22, 23]⟩,
      ⟨.or, [24, 25]⟩,
      ⟨.or, [26, 27]⟩,
      ⟨.or, [28, 29]⟩], 30⟩
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · intro j hj i hi
    change j < 19 at hj
    interval_cases j <;>
      simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt, witness,
        List.getD_eq_getElem?_getD] <;> omega
