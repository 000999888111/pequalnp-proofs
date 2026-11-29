import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64146 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126914 (5 * i.val + j.val)) C) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 7]⟩,
      ⟨.or, [4, 6]⟩,
      ⟨.or, [2, 5]⟩,
      ⟨.or, [0, 9]⟩,
      ⟨.or, [8, 12]⟩,
      ⟨.and, [10, 14]⟩,
      ⟨.or, [1, 13]⟩,
      ⟨.or, [12, 16]⟩,
      ⟨.and, [11, 17]⟩,
      ⟨.or, [15, 18]⟩], 19⟩
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg <;> subst g <;> simp
  · intro j hj i hi
    change j < 10 at hj
    interval_cases j <;>
      simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt, witness,
        List.getD_eq_getElem?_getD] <;> omega
