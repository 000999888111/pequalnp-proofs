import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80330

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [16, 9]⟩, ⟨GateOp.or, [15, 7]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩], 29⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17695885977 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80330

theorem PEqualNP.Outside.L_meta_80330 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17695885977 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80330.C0, PEqualNP.Outside.L_meta_80330.m0, PEqualNP.Outside.L_meta_80330.r0, by decide, PEqualNP.Outside.L_meta_80330.e0⟩
