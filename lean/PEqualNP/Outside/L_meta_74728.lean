import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74728

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983523 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74728

theorem PEqualNP.Outside.L_meta_74728 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983523 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74728.C0, PEqualNP.Outside.L_meta_74728.m0, PEqualNP.Outside.L_meta_74728.r0, by decide, PEqualNP.Outside.L_meta_74728.e0⟩
