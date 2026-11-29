import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66688

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [12, 0]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.or, [20, 4]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [23, 1]⟩,
    ⟨GateOp.or, [24, 2]⟩,
    ⟨GateOp.and, [25, 10]⟩,
    ⟨GateOp.or, [23, 3]⟩,
    ⟨GateOp.and, [27, 11]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [29, 19]⟩,
    ⟨GateOp.or, [30, 22]⟩,
    ⟨GateOp.or, [31, 26]⟩,
    ⟨GateOp.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_66688

open PEqualNP.Outside.L_meta_66688 in
theorem PEqualNP.Outside.L_meta_66688 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17057040244 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
