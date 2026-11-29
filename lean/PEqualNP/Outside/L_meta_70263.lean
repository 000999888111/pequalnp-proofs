import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70263

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [10, 5]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.and, [15, 11]⟩,
    ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.and, [17, 16]⟩,
    ⟨GateOp.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_70263

open PEqualNP.Outside.L_meta_70263 in
theorem PEqualNP.Outside.L_meta_70263 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12920071 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
