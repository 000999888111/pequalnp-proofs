import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67150

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.and, [20, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 9]⟩,
    ⟨GateOp.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_67150

open PEqualNP.Outside.L_meta_67150 in
theorem PEqualNP.Outside.L_meta_67150 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47382247103 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
