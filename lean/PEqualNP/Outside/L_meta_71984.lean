import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71984

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [20, 16]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_71984

open PEqualNP.Outside.L_meta_71984 in
theorem PEqualNP.Outside.L_meta_71984 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563438 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
