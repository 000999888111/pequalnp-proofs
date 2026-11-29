import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66714

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 25]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 24]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 28]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_66714

theorem PEqualNP.Outside.L_meta_66714 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13182818557 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66714.C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66714.C]
  · decide
  · decide
