import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80676

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [16, 10]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩], 29⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45946689068 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80676

theorem PEqualNP.Outside.L_meta_80676 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45946689068 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80676.C0, PEqualNP.Outside.L_meta_80676.m0, PEqualNP.Outside.L_meta_80676.r0, by decide, PEqualNP.Outside.L_meta_80676.e0⟩
