import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70952

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_70952

theorem PEqualNP.Outside.L_meta_70952 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46315072039 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70952.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_70952.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
