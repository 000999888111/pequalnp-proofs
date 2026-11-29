import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65346

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [20, 17]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_65346

open PEqualNP.Outside.L_meta_65346 in
theorem PEqualNP.Outside.L_meta_65346 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449255 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
