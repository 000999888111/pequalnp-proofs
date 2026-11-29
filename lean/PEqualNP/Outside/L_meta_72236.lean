import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72236

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.and, [10, 8]⟩,
    ⟨GateOp.or, [13, 5]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [15, 11]⟩,
    ⟨GateOp.or, [17, 14]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.and, [19, 16]⟩,
    ⟨GateOp.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_72236

open PEqualNP.Outside.L_meta_72236 in
theorem PEqualNP.Outside.L_meta_72236 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658339 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
