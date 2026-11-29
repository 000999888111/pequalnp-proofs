import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70126

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [1, 12]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.or, [17, 13]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.and, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_70126

open PEqualNP.Outside.L_meta_70126 in
theorem PEqualNP.Outside.L_meta_70126 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788065 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
