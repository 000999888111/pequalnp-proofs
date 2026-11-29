import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81022

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [9, 13]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.or, [15, 14]⟩,
    ⟨GateOp.and, [15, 14]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.or, [20, 17]⟩,
    ⟨GateOp.and, [9, 18]⟩,
    ⟨GateOp.and, [21, 19]⟩,
    ⟨GateOp.or, [23, 22]⟩], 24⟩

end PEqualNP.Outside.L_meta_81022

open PEqualNP.Outside.L_meta_81022 in
theorem PEqualNP.Outside.L_meta_81022 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20706615816 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
