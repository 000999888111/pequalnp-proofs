import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80568

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 5]⟩], 26⟩

end PEqualNP.Outside.L_meta_80568

theorem PEqualNP.Outside.L_meta_80568 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67752555168 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80568.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80568.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
