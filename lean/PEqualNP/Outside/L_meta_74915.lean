import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74915

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [5, 0]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.and, [9, 2]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.and, [20, 20]⟩, ⟨GateOp.or, [9, 18]⟩, ⟨GateOp.and, [21, 17]⟩, ⟨GateOp.or, [9, 20]⟩, ⟨GateOp.or, [24, 5]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [26, 25]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.not, [28]⟩, ⟨GateOp.or, [14, 29]⟩], 30⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081037 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74915

theorem PEqualNP.Outside.L_meta_74915 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081037 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74915.C0, PEqualNP.Outside.L_meta_74915.m0, PEqualNP.Outside.L_meta_74915.r0, by decide, PEqualNP.Outside.L_meta_74915.e0⟩
