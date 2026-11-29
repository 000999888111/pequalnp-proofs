import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66272

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [11, 2]⟩,
    ⟨GateOp.and, [15, 12]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [9, 18]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.or, [20, 4]⟩,
    ⟨GateOp.or, [13, 21]⟩,
    ⟨GateOp.or, [19, 16]⟩,
    ⟨GateOp.and, [23, 22]⟩], 24⟩

end PEqualNP.Outside.L_meta_66272

open PEqualNP.Outside.L_meta_66272 in
theorem PEqualNP.Outside.L_meta_66272 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45785104648 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
