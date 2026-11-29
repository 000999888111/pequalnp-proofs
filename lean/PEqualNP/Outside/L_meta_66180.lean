import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66180

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [16, 0]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [25, 18]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_66180

open PEqualNP.Outside.L_meta_66180 in
theorem PEqualNP.Outside.L_meta_66180 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20335161385 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
