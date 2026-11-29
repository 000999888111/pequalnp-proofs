import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74123

private def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [8, 17]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [21, 22]⟩
  ]
  output := 23

private theorem witness_basis : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

private theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt witness
  decide

private theorem witness_size : witness.size ≤ 14 := by
  decide

private theorem witness_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983781 (5 * i.val + j.val))
      witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_74123

theorem PEqualNP.Outside.L_meta_74123 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983781 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74123.witness,
   PEqualNP.Outside.L_meta_74123.witness_basis,
   PEqualNP.Outside.L_meta_74123.witness_readsBack,
   PEqualNP.Outside.L_meta_74123.witness_size,
   PEqualNP.Outside.L_meta_74123.witness_represents⟩
