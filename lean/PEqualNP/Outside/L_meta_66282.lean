import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66282

private def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 19]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [8, 21]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [11, 24]⟩,
    ⟨.or, [25, 26]⟩
  ]
  output := 27

private theorem witness_monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

private theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt witness
  decide

private theorem witness_size : witness.size ≤ 16 := by
  decide

private theorem witness_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66468878635 (6 * i.val + j.val))
      witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_66282

theorem PEqualNP.Outside.L_meta_66282 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66468878635 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66282.witness,
   PEqualNP.Outside.L_meta_66282.witness_monotone,
   PEqualNP.Outside.L_meta_66282.witness_readsBack,
   PEqualNP.Outside.L_meta_66282.witness_size,
   PEqualNP.Outside.L_meta_66282.witness_represents⟩
