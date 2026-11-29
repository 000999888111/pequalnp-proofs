import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80160

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 0]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [8, 1]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [16, 15]⟩,
    ⟨GateOp.or, [18, 13]⟩,
    ⟨GateOp.or, [19, 17]⟩,
    ⟨GateOp.and, [15, 17]⟩,
    ⟨GateOp.and, [7, 13]⟩,
    ⟨GateOp.or, [22, 21]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.or, [23, 4]⟩,
    ⟨GateOp.or, [25, 24]⟩,
    ⟨GateOp.and, [20, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_80160

open PEqualNP.Outside.L_meta_80160 in
theorem PEqualNP.Outside.L_meta_80160 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30087407205 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
