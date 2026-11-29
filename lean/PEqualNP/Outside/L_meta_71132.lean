import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71132

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_71132

theorem PEqualNP.Outside.L_meta_71132 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20793989473 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71132.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_71132.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
