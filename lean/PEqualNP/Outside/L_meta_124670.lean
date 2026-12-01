import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124670

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

private def witness : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [19, 22]⟩,
    ⟨.or, [20, 23]⟩], 24⟩

private theorem witness_basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

private theorem witness_readsBack : ReadsBack 10 witness := by
  have h : ∀ j : Fin 15, (gateAt witness j.val).inputs.all
      (fun i => decide (i < 10 + j.val)) = true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_124670

theorem PEqualNP.Outside.L_meta_124670 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607819 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_124670.witness,
    PEqualNP.Outside.L_meta_124670.witness_basis,
    PEqualNP.Outside.L_meta_124670.witness_readsBack, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
