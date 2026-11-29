import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63700

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_63700

theorem PEqualNP.Outside.L_meta_63700 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16225377 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63700.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_63700.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
