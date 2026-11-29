import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71036

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 26]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_71036

theorem PEqualNP.Outside.L_meta_71036 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13719480811 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71036.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_71036.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
