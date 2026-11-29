import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79980

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.or, [6, 13]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.and, [5, 13]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩,
    ⟨GateOp.or, [25, 3]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_79980

open PEqualNP.Outside.L_meta_79980 in
theorem PEqualNP.Outside.L_meta_79980 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30568003418 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
