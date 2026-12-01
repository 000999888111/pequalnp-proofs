import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116018

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

private def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [15]⟩], 16⟩

private theorem witness_basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

private theorem witness_readsBack : ReadsBack 10 witness := by
  have h : ∀ j : Fin 7, (gateAt witness j.val).inputs.all
      (fun i => decide (i < 10 + j.val)) = true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_116018

theorem PEqualNP.Outside.L_meta_116018 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235617 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116018.witness,
    PEqualNP.Outside.L_meta_116018.witness_basis,
    PEqualNP.Outside.L_meta_116018.witness_readsBack, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
