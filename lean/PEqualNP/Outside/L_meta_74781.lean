import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74781

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [2, 9]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.and, [5, 2]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [5, 21]⟩, ⟨GateOp.or, [20, 22]⟩, ⟨GateOp.or, [21, 23]⟩, ⟨GateOp.not, [25]⟩, ⟨GateOp.and, [26, 27]⟩], 28⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983882 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74781

theorem PEqualNP.Outside.L_meta_74781 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983882 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74781.C0, PEqualNP.Outside.L_meta_74781.m0, PEqualNP.Outside.L_meta_74781.r0, by decide, PEqualNP.Outside.L_meta_74781.e0⟩
