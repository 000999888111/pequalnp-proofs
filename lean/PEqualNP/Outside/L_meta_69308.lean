import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69308

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [17, 6]⟩,
    ⟨GateOp.or, [19, 11]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [22, 11]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.or, [25, 11]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [28, 18]⟩,
    ⟨GateOp.or, [29, 21]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_69308

open PEqualNP.Outside.L_meta_69308 in
theorem PEqualNP.Outside.L_meta_69308 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61868908941 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
