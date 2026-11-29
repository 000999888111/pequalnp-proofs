import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71810

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [11, 6]⟩,
    ⟨GateOp.and, [10, 13]⟩,
    ⟨GateOp.and, [12, 9]⟩,
    ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.or, [17, 15]⟩,
    ⟨GateOp.or, [18, 16]⟩], 19⟩

end PEqualNP.Outside.L_meta_71810

open PEqualNP.Outside.L_meta_71810 in
theorem PEqualNP.Outside.L_meta_71810 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495841 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
