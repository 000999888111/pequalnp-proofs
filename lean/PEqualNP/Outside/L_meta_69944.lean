import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69944

private def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.or, [4, 6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.or, [13, 2]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [15, 18]⟩
  ]
  output := 19

private theorem witness_basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

private theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt witness
  decide

private theorem witness_size : witness.size ≤ 10 := by
  decide

private theorem witness_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637985 (5 * i.val + j.val))
      witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_69944

theorem PEqualNP.Outside.L_meta_69944 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637985 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_69944.witness,
   PEqualNP.Outside.L_meta_69944.witness_basis,
   PEqualNP.Outside.L_meta_69944.witness_readsBack,
   PEqualNP.Outside.L_meta_69944.witness_size,
   PEqualNP.Outside.L_meta_69944.witness_represents⟩
