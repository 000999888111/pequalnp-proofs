import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80336

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [19, 7]⟩, ⟨GateOp.and, [0, 17]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.and, [4, 20]⟩, ⟨GateOp.and, [5, 16]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩, ⟨GateOp.or, [30, 26]⟩], 31⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44486592052 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80336

theorem PEqualNP.Outside.L_meta_80336 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44486592052 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80336.C0, PEqualNP.Outside.L_meta_80336.m0, PEqualNP.Outside.L_meta_80336.r0, by decide, PEqualNP.Outside.L_meta_80336.e0⟩
