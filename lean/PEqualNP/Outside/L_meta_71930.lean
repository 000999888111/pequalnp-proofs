import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71930

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.or, [20, 18]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_71930

open PEqualNP.Outside.L_meta_71930 in
theorem PEqualNP.Outside.L_meta_71930 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561191 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
