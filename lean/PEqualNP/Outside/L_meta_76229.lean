import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76229

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [16, 6]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [18, 1]⟩, ⟨GateOp.or, [21, 19]⟩, ⟨GateOp.and, [23, 22]⟩, ⟨GateOp.or, [5, 20]⟩, ⟨GateOp.or, [24, 25]⟩], 26⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67970077234 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_76229

theorem PEqualNP.Outside.L_meta_76229 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67970077234 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76229.C0, PEqualNP.Outside.L_meta_76229.m0, PEqualNP.Outside.L_meta_76229.r0, by decide, PEqualNP.Outside.L_meta_76229.e0⟩
