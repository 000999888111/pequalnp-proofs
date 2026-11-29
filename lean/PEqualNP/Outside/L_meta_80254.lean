import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80254

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.and, [13, 11]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80254

open PEqualNP.Outside.L_meta_80254 in
theorem PEqualNP.Outside.L_meta_80254 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50524199760 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
