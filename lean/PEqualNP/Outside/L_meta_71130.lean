import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71130

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_71130

theorem PEqualNP.Outside.L_meta_71130 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41486742534 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71130.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_71130.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
