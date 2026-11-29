import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80074

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [18, 13]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.and, [5, 12]⟩,
    ⟨GateOp.or, [21, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 4]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_80074

open PEqualNP.Outside.L_meta_80074 in
theorem PEqualNP.Outside.L_meta_80074 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26842658126 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
