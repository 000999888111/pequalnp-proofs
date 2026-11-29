import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80672

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.or, [19, 6]⟩, ⟨GateOp.and, [0, 16]⟩, ⟨GateOp.and, [12, 18]⟩, ⟨GateOp.and, [2, 20]⟩, ⟨GateOp.and, [5, 15]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [25, 23]⟩, ⟨GateOp.or, [26, 24]⟩], 27⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7524235174 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80672

theorem PEqualNP.Outside.L_meta_80672 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7524235174 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80672.C0, PEqualNP.Outside.L_meta_80672.m0, PEqualNP.Outside.L_meta_80672.r0, by decide, PEqualNP.Outside.L_meta_80672.e0⟩
