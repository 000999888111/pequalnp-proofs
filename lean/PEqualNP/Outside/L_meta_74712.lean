import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74712

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [16, 1]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.and, [18, 15]⟩, ⟨GateOp.or, [0, 20]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [21, 8]⟩, ⟨GateOp.not, [23]⟩, ⟨GateOp.or, [0, 19]⟩, ⟨GateOp.and, [25, 22]⟩, ⟨GateOp.or, [24, 26]⟩], 27⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26956399 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74712

theorem PEqualNP.Outside.L_meta_74712 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26956399 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74712.C0, PEqualNP.Outside.L_meta_74712.m0, PEqualNP.Outside.L_meta_74712.r0, by decide, PEqualNP.Outside.L_meta_74712.e0⟩
