import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80318

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [16, 9]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.or, [14, 6]⟩, ⟨GateOp.or, [19, 10]⟩, ⟨GateOp.or, [18, 6]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.and, [12, 21]⟩, ⟨GateOp.and, [13, 20]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.and, [5, 22]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [27, 25]⟩, ⟨GateOp.or, [28, 26]⟩], 29⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67471366111 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80318

theorem PEqualNP.Outside.L_meta_80318 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67471366111 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80318.C0, PEqualNP.Outside.L_meta_80318.m0, PEqualNP.Outside.L_meta_80318.r0, by decide, PEqualNP.Outside.L_meta_80318.e0⟩
