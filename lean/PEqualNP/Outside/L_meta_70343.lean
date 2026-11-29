import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70343

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.and, [14, 13]⟩,
    ⟨GateOp.or, [5, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_70343

open PEqualNP.Outside.L_meta_70343 in
theorem PEqualNP.Outside.L_meta_70343 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15830113 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
