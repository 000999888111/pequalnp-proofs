import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73667

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [10, 13]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_73667

open PEqualNP.Outside.L_meta_73667 in
theorem PEqualNP.Outside.L_meta_73667 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873903 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
