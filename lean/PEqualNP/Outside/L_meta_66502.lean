import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66502

private def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 15]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [7, 18]⟩,
    ⟨.or, [6, 18]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 21]⟩,
    ⟨.and, [14, 20]⟩,
    ⟨.and, [12, 19]⟩,
    ⟨.and, [13, 17]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.and, [1, 22]⟩,
    ⟨.or, [23, 24]⟩,
    ⟨.or, [25, 26]⟩,
    ⟨.or, [27, 28]⟩,
    ⟨.or, [29, 30]⟩
  ]
  output := 31

private theorem witness_monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

private theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt witness
  decide

private theorem witness_size : witness.size ≤ 26 := by
  decide

private theorem witness_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34069746125 (6 * i.val + j.val))
      witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_66502

theorem PEqualNP.Outside.L_meta_66502 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34069746125 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66502.witness,
   PEqualNP.Outside.L_meta_66502.witness_monotone,
   PEqualNP.Outside.L_meta_66502.witness_readsBack,
   PEqualNP.Outside.L_meta_66502.witness_size,
   PEqualNP.Outside.L_meta_66502.witness_represents⟩
