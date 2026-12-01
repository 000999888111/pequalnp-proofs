import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120134.W

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120134.W

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_120134 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400739 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_120134.W.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_120134.W.C],
   by first | decide | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel) | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide +kernel),
   by decide,
   by first | decide +kernel | (unfold PEqualNP.Represents.Represents; decide +kernel)⟩
