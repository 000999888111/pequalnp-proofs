import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74783

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [4, 9]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.and, [19, 9]⟩, ⟨GateOp.or, [6, 17]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.and, [0, 21]⟩, ⟨GateOp.or, [19, 8]⟩, ⟨GateOp.or, [24, 22]⟩, ⟨GateOp.or, [16, 20]⟩, ⟨GateOp.or, [26, 12]⟩, ⟨GateOp.not, [27]⟩, ⟨GateOp.and, [25, 28]⟩], 29⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983883 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74783

theorem PEqualNP.Outside.L_meta_74783 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983883 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74783.C0, PEqualNP.Outside.L_meta_74783.m0, PEqualNP.Outside.L_meta_74783.r0, by decide, PEqualNP.Outside.L_meta_74783.e0⟩
