import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81228

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.and, [1, 18]⟩, ⟨GateOp.and, [2, 16]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.and, [5, 17]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩], 30⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32131164144 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_81228

theorem PEqualNP.Outside.L_meta_81228 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32131164144 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_81228.C0, PEqualNP.Outside.L_meta_81228.m0, PEqualNP.Outside.L_meta_81228.r0, by decide, PEqualNP.Outside.L_meta_81228.e0⟩
