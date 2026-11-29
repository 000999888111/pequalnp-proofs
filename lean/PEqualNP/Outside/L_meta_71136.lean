import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71136

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [25, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_71136

theorem PEqualNP.Outside.L_meta_71136 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42386269707 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71136.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_71136.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
