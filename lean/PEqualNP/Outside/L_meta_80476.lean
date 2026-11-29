import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80476

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [17, 20]⟩, ⟨GateOp.and, [18, 8]⟩, ⟨GateOp.and, [12, 9]⟩, ⟨GateOp.and, [19, 10]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [27, 24]⟩, ⟨GateOp.or, [28, 25]⟩], 29⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41152100154 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80476

theorem PEqualNP.Outside.L_meta_80476 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41152100154 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80476.C0, PEqualNP.Outside.L_meta_80476.m0, PEqualNP.Outside.L_meta_80476.r0, by decide, PEqualNP.Outside.L_meta_80476.e0⟩
