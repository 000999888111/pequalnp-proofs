import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80210

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [18, 17]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.and, [19, 14]⟩,
    ⟨GateOp.or, [23, 22]⟩], 24⟩

end PEqualNP.Outside.L_meta_80210

open PEqualNP.Outside.L_meta_80210 in
theorem PEqualNP.Outside.L_meta_80210 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5057401621 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
