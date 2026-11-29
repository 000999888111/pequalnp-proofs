import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80386

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.and, [15, 10]⟩,
    ⟨GateOp.and, [16, 11]⟩,
    ⟨GateOp.or, [6, 17]⟩,
    ⟨GateOp.or, [22, 18]⟩,
    ⟨GateOp.or, [23, 19]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩], 26⟩

end PEqualNP.Outside.L_meta_80386

open PEqualNP.Outside.L_meta_80386 in
theorem PEqualNP.Outside.L_meta_80386 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3578248417 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
