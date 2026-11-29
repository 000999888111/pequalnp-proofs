import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65784

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [4, 16]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [21, 23]⟩, ⟨GateOp.and, [22, 24]⟩], 25⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395397 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_65784

theorem PEqualNP.Outside.L_meta_65784 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395397 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65784.C0, PEqualNP.Outside.L_meta_65784.m0, PEqualNP.Outside.L_meta_65784.r0, by decide, PEqualNP.Outside.L_meta_65784.e0⟩
