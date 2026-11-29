import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71958

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [14, 9]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [17, 15]⟩,
    ⟨GateOp.or, [18, 16]⟩], 19⟩

end PEqualNP.Outside.L_meta_71958

open PEqualNP.Outside.L_meta_71958 in
theorem PEqualNP.Outside.L_meta_71958 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561383 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
