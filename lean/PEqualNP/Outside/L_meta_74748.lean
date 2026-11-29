import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74748

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [9, 2]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [17, 6]⟩, ⟨GateOp.or, [3, 18]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.and, [13, 1]⟩, ⟨GateOp.or, [20, 10]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.or, [23, 22]⟩, ⟨GateOp.not, [22]⟩, ⟨GateOp.not, [21]⟩, ⟨GateOp.not, [24]⟩, ⟨GateOp.and, [27, 26]⟩], 28⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983751 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74748

theorem PEqualNP.Outside.L_meta_74748 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983751 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74748.C0, PEqualNP.Outside.L_meta_74748.m0, PEqualNP.Outside.L_meta_74748.r0, by decide, PEqualNP.Outside.L_meta_74748.e0⟩
