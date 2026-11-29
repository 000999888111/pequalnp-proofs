import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68514

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [16, 10]⟩, ⟨GateOp.or, [17, 8]⟩, ⟨GateOp.or, [17, 9]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.and, [3, 18]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [27, 24]⟩], 28⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10650956364 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_68514

theorem PEqualNP.Outside.L_meta_68514 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10650956364 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_68514.C0, PEqualNP.Outside.L_meta_68514.m0, PEqualNP.Outside.L_meta_68514.r0, by decide, PEqualNP.Outside.L_meta_68514.e0⟩
