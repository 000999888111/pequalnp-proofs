import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80392

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [6, 13]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.and, [4, 12]⟩,
    ⟨GateOp.and, [5, 16]⟩,
    ⟨GateOp.or, [17, 14]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_80392

open PEqualNP.Outside.L_meta_80392 in
theorem PEqualNP.Outside.L_meta_80392 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11358130165 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
