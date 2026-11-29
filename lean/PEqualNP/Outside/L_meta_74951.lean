import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74951

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 2]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [5, 4]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [23, 20]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [26, 25]⟩, ⟨GateOp.and, [26, 18]⟩, ⟨GateOp.not, [28]⟩], 30⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30268909 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74951

theorem PEqualNP.Outside.L_meta_74951 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30268909 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74951.C0, PEqualNP.Outside.L_meta_74951.m0, PEqualNP.Outside.L_meta_74951.r0, by decide, PEqualNP.Outside.L_meta_74951.e0⟩
