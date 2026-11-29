import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72328

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.and, [4, 12]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [18, 16]⟩,
    ⟨GateOp.or, [19, 17]⟩,
    ⟨GateOp.not, [20]⟩], 21⟩

end PEqualNP.Outside.L_meta_72328

open PEqualNP.Outside.L_meta_72328 in
theorem PEqualNP.Outside.L_meta_72328 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22660655 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
