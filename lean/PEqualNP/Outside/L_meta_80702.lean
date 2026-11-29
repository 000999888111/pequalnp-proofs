import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80702

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.and, [5, 13]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_80702

open PEqualNP.Outside.L_meta_80702 in
theorem PEqualNP.Outside.L_meta_80702 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18489419234 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
