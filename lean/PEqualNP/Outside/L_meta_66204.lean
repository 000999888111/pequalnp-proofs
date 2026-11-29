import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66204

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [0, 21]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_66204

open PEqualNP.Outside.L_meta_66204 in
theorem PEqualNP.Outside.L_meta_66204 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65382033197 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
