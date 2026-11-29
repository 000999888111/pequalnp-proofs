import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80324

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [1, 15]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [23, 19]⟩, ⟨GateOp.or, [24, 20]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 22]⟩], 27⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37609081252 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80324

theorem PEqualNP.Outside.L_meta_80324 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37609081252 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80324.C0, PEqualNP.Outside.L_meta_80324.m0, PEqualNP.Outside.L_meta_80324.r0, by decide, PEqualNP.Outside.L_meta_80324.e0⟩
