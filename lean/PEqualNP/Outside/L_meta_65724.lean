import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65724

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_65724

theorem PEqualNP.Outside.L_meta_65724 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362631 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65724.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_65724.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
