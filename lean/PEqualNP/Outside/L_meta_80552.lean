import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80552

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80552

theorem PEqualNP.Outside.L_meta_80552 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4805997214 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80552.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80552.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
