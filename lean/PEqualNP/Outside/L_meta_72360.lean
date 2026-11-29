import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72360

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  ⟨[⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [18, 20]⟩,
    ⟨GateOp.not, [21]⟩], 22⟩

end PEqualNP.Outside.L_meta_72360

theorem PEqualNP.Outside.L_meta_72360 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22662630 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72360.W,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_72360.W],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩
