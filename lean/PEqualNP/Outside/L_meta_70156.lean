import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70156

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [8, 4]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_70156

open PEqualNP.Outside.L_meta_70156 in
theorem PEqualNP.Outside.L_meta_70156 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11766880 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
