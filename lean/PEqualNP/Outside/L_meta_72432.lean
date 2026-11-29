import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72432

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [10, 7]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_72432

open PEqualNP.Outside.L_meta_72432 in
theorem PEqualNP.Outside.L_meta_72432 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616035 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
