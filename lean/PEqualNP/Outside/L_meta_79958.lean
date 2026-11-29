import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79958

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [10, 0]⟩,
    ⟨GateOp.and, [12, 2]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [8, 15]⟩,
    ⟨GateOp.or, [4, 9]⟩,
    ⟨GateOp.or, [19, 18]⟩,
    ⟨GateOp.or, [17, 14]⟩,
    ⟨GateOp.or, [3, 21]⟩,
    ⟨GateOp.and, [16, 22]⟩,
    ⟨GateOp.and, [20, 13]⟩,
    ⟨GateOp.or, [24, 23]⟩], 25⟩

end PEqualNP.Outside.L_meta_79958

open PEqualNP.Outside.L_meta_79958 in
theorem PEqualNP.Outside.L_meta_79958 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 281618028 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
