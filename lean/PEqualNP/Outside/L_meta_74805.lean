import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74805

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [16, 19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26985961 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74805

theorem PEqualNP.Outside.L_meta_74805 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26985961 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74805.C0, PEqualNP.Outside.L_meta_74805.m0, PEqualNP.Outside.L_meta_74805.r0, by decide, PEqualNP.Outside.L_meta_74805.e0⟩
