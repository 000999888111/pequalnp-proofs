import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76540

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.or, [6, 13]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.and, [14, 17]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_76540

open PEqualNP.Outside.L_meta_76540 in
theorem PEqualNP.Outside.L_meta_76540 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35196006861 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
