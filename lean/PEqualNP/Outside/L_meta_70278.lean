import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70278

private def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [6, 16]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [7, 18]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [21, 22]⟩
  ]
  output := 23

private theorem witness_basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

private theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt witness
  decide

private theorem witness_size : witness.size ≤ 14 := by
  decide

private theorem witness_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950725 (5 * i.val + j.val))
      witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_70278

theorem PEqualNP.Outside.L_meta_70278 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950725 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_70278.witness,
   PEqualNP.Outside.L_meta_70278.witness_basis,
   PEqualNP.Outside.L_meta_70278.witness_readsBack,
   PEqualNP.Outside.L_meta_70278.witness_size,
   PEqualNP.Outside.L_meta_70278.witness_represents⟩
