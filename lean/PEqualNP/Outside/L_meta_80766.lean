import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80766

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.and, [2, 17]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [23, 20]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [25, 22]⟩], 26⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15099623247 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80766

theorem PEqualNP.Outside.L_meta_80766 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15099623247 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80766.C0, PEqualNP.Outside.L_meta_80766.m0, PEqualNP.Outside.L_meta_80766.r0, by decide, PEqualNP.Outside.L_meta_80766.e0⟩
