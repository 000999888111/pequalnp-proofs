import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69288

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [17, 13]⟩,
    ⟨GateOp.or, [1, 12]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.and, [19, 11]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 10]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_69288

open PEqualNP.Outside.L_meta_69288 in
theorem PEqualNP.Outside.L_meta_69288 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28930436822 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
