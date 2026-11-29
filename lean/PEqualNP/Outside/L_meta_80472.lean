import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80472

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [16, 10]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.and, [12, 9]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [23, 20]⟩, ⟨GateOp.or, [24, 21]⟩, ⟨GateOp.or, [25, 22]⟩], 26⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9344420386 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80472

theorem PEqualNP.Outside.L_meta_80472 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9344420386 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80472.C0, PEqualNP.Outside.L_meta_80472.m0, PEqualNP.Outside.L_meta_80472.r0, by decide, PEqualNP.Outside.L_meta_80472.e0⟩
