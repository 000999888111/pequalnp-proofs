import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81046

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [16, 1]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [17, 6]⟩, ⟨GateOp.and, [15, 19]⟩, ⟨GateOp.and, [18, 9]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [27, 24]⟩], 28⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10195993049 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_81046

theorem PEqualNP.Outside.L_meta_81046 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10195993049 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_81046.C0, PEqualNP.Outside.L_meta_81046.m0, PEqualNP.Outside.L_meta_81046.r0, by decide, PEqualNP.Outside.L_meta_81046.e0⟩
