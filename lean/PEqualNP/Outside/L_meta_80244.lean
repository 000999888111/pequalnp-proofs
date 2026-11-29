import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80244

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80244

open PEqualNP.Outside.L_meta_80244 in
theorem PEqualNP.Outside.L_meta_80244 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13402806179 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
