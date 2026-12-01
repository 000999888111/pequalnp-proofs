import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116030

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

private def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [14]⟩], 15⟩

private theorem witness_basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

private theorem witness_readsBack : ReadsBack 10 witness := by
  have h : ∀ j : Fin 6, (gateAt witness j.val).inputs.all
      (fun i => decide (i < 10 + j.val)) = true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_116030

theorem PEqualNP.Outside.L_meta_116030 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235747 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116030.witness,
    PEqualNP.Outside.L_meta_116030.witness_basis,
    PEqualNP.Outside.L_meta_116030.witness_readsBack, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
