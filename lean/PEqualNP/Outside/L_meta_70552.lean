import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70552

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.not, [17]⟩], 18⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229574 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_70552

theorem PEqualNP.Outside.L_meta_70552 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229574 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70552.C0, PEqualNP.Outside.L_meta_70552.m0, PEqualNP.Outside.L_meta_70552.r0, by decide, PEqualNP.Outside.L_meta_70552.e0⟩
