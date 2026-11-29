import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67810

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.and, [0, 16]⟩, ⟨GateOp.and, [1, 15]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.and, [5, 17]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [23, 20]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [25, 22]⟩], 26⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57260722606 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_67810

theorem PEqualNP.Outside.L_meta_67810 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57260722606 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67810.C0, PEqualNP.Outside.L_meta_67810.m0, PEqualNP.Outside.L_meta_67810.r0, by decide, PEqualNP.Outside.L_meta_67810.e0⟩
