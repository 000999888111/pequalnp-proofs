import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62100

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [19, 10]⟩, ⟨GateOp.or, [16, 6]⟩, ⟨GateOp.and, [0, 20]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.and, [4, 21]⟩, ⟨GateOp.and, [5, 17]⟩, ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩, ⟨GateOp.or, [30, 26]⟩, ⟨GateOp.or, [31, 27]⟩], 32⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45591266199 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62100

theorem PEqualNP.Outside.L_meta_62100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45591266199 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62100.C0, PEqualNP.Outside.L_meta_62100.m0, PEqualNP.Outside.L_meta_62100.r0, by decide, PEqualNP.Outside.L_meta_62100.e0⟩
