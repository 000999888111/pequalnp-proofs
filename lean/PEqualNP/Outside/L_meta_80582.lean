import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80582

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80582

theorem PEqualNP.Outside.L_meta_80582 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46921156191 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80582.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80582.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
