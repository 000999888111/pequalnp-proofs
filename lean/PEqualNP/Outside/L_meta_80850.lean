import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80850

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.and, [17, 15]⟩,
    ⟨GateOp.or, [7, 14]⟩,
    ⟨GateOp.or, [16, 13]⟩,
    ⟨GateOp.or, [19, 3]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [18, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_80850

open PEqualNP.Outside.L_meta_80850 in
theorem PEqualNP.Outside.L_meta_80850 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7362289664 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
