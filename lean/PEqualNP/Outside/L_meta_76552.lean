import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76552

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [15, 1]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [19, 2]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.or, [19, 0]⟩,
    ⟨GateOp.or, [22, 4]⟩,
    ⟨GateOp.and, [23, 9]⟩,
    ⟨GateOp.or, [23, 3]⟩,
    ⟨GateOp.and, [25, 10]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [27, 2]⟩,
    ⟨GateOp.and, [28, 11]⟩,
    ⟨GateOp.or, [14, 18]⟩,
    ⟨GateOp.or, [30, 21]⟩,
    ⟨GateOp.or, [31, 24]⟩,
    ⟨GateOp.or, [32, 26]⟩,
    ⟨GateOp.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_76552

open PEqualNP.Outside.L_meta_76552 in
theorem PEqualNP.Outside.L_meta_76552 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65931208634 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
