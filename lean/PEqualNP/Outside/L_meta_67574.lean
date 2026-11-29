import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67574

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [1, 15]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.and, [5, 16]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [24, 2]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩], 28⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42457890320 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_67574

theorem PEqualNP.Outside.L_meta_67574 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42457890320 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67574.C0, PEqualNP.Outside.L_meta_67574.m0, PEqualNP.Outside.L_meta_67574.r0, by decide, PEqualNP.Outside.L_meta_67574.e0⟩
