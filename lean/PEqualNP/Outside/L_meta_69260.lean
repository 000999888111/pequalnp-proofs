import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69260

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [22, 6]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_69260

open PEqualNP.Outside.L_meta_69260 in
theorem PEqualNP.Outside.L_meta_69260 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36924997738 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
