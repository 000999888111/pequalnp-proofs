import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80864

private def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.or, [5, 11]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.or, [13, 2]⟩,
    ⟨.or, [12, 18]⟩,
    ⟨.or, [18, 0]⟩,
    ⟨.and, [17, 20]⟩,
    ⟨.or, [14, 4]⟩,
    ⟨.and, [19, 22]⟩,
    ⟨.or, [21, 23]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [24, 25]⟩
  ]
  output := 26

private theorem witness_basis : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

private theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt witness
  decide

private theorem witness_size : witness.size ≤ 15 := by
  decide

private theorem witness_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32078712993 (6 * i.val + j.val))
      witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_80864

theorem PEqualNP.Outside.L_meta_80864 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32078712993 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_80864.witness,
   PEqualNP.Outside.L_meta_80864.witness_basis,
   PEqualNP.Outside.L_meta_80864.witness_readsBack,
   PEqualNP.Outside.L_meta_80864.witness_size,
   PEqualNP.Outside.L_meta_80864.witness_represents⟩
