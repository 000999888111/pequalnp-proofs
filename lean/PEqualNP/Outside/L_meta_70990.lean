import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70990

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_70990

theorem PEqualNP.Outside.L_meta_70990 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24256045738 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70990.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_70990.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
