import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80326

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.and, [16, 8]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [23, 20]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [25, 22]⟩], 26⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4839969726 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80326

theorem PEqualNP.Outside.L_meta_80326 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4839969726 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80326.C0, PEqualNP.Outside.L_meta_80326.m0, PEqualNP.Outside.L_meta_80326.r0, by decide, PEqualNP.Outside.L_meta_80326.e0⟩
