import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70157

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.and, [6, 10]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.and, [8, 4]⟩,
    ⟨GateOp.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70157

open PEqualNP.Outside.L_meta_70157 in
theorem PEqualNP.Outside.L_meta_70157 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11766881 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
