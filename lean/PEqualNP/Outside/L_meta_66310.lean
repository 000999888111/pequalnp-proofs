import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66310

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_66310

theorem PEqualNP.Outside.L_meta_66310 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48829580126 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66310.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66310.C]
  · decide
  · decide
