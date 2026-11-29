import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70300

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [11, 10]⟩,
    ⟨GateOp.or, [13, 5]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [15, 12]⟩,
    ⟨GateOp.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70300

open PEqualNP.Outside.L_meta_70300 in
theorem PEqualNP.Outside.L_meta_70300 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999137 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
