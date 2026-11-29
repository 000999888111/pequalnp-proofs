import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70493

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [15, 16]⟩,
    ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.not, [18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70493

theorem PEqualNP.Outside.L_meta_70493 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096484 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70493.W,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_70493.W],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩
