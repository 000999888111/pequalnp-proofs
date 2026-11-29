import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74722

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [6, 7]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.and, [4, 4]⟩, ⟨GateOp.and, [8, 1]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.or, [15, 21]⟩, ⟨GateOp.and, [22, 19]⟩, ⟨GateOp.not, [23]⟩, ⟨GateOp.and, [24, 20]⟩], 25⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958447 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74722

theorem PEqualNP.Outside.L_meta_74722 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958447 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74722.C0, PEqualNP.Outside.L_meta_74722.m0, PEqualNP.Outside.L_meta_74722.r0, by decide, PEqualNP.Outside.L_meta_74722.e0⟩
