import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67578

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [17, 4]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.and, [18, 9]⟩, ⟨GateOp.and, [16, 10]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩], 27⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18394209065 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_67578

theorem PEqualNP.Outside.L_meta_67578 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18394209065 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67578.C0, PEqualNP.Outside.L_meta_67578.m0, PEqualNP.Outside.L_meta_67578.r0, by decide, PEqualNP.Outside.L_meta_67578.e0⟩
