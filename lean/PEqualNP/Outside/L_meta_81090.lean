import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81090

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_81090

theorem PEqualNP.Outside.L_meta_81090 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30662627653 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_81090.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_81090.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
