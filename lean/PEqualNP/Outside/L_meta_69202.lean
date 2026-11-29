import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69202

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.or, [17, 5]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.and, [2, 10]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [21, 11]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [23, 16]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 22]⟩], 27⟩

end PEqualNP.Outside.L_meta_69202

open PEqualNP.Outside.L_meta_69202 in
theorem PEqualNP.Outside.L_meta_69202 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8766341954 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
