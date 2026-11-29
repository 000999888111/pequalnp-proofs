import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66836

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 26]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩], 30⟩

end PEqualNP.Outside.L_meta_66836

theorem PEqualNP.Outside.L_meta_66836 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21174026870 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66836.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66836.C]
  · decide
  · decide
