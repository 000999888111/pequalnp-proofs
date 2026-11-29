import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74740

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [5]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.or, [6, 20]⟩, ⟨GateOp.and, [21, 17]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983715 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74740

theorem PEqualNP.Outside.L_meta_74740 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983715 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74740.C0, PEqualNP.Outside.L_meta_74740.m0, PEqualNP.Outside.L_meta_74740.r0, by decide, PEqualNP.Outside.L_meta_74740.e0⟩
