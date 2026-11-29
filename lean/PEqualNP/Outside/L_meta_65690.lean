import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65690

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_65690

theorem PEqualNP.Outside.L_meta_65690 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362468 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65690.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_65690.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
