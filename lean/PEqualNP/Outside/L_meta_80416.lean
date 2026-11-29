import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80416

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [13, 9]⟩,
    ⟨GateOp.or, [16, 15]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.and, [14, 19]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.and, [13, 22]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_80416

open PEqualNP.Outside.L_meta_80416 in
theorem PEqualNP.Outside.L_meta_80416 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18073775248 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
