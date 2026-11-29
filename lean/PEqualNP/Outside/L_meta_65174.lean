import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65174

private def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [5, 15]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 19]⟩
  ]
  output := 20

private theorem witness_monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

private theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt witness
  decide

private theorem witness_size : witness.size ≤ 12 := by
  decide

private theorem witness_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400750 (5 * i.val + j.val))
      witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_65174

theorem PEqualNP.Outside.L_meta_65174 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400750 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_65174.witness,
   PEqualNP.Outside.L_meta_65174.witness_monotone,
   PEqualNP.Outside.L_meta_65174.witness_readsBack,
   PEqualNP.Outside.L_meta_65174.witness_size,
   PEqualNP.Outside.L_meta_65174.witness_represents⟩
