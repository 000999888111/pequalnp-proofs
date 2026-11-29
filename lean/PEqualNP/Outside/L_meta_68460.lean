import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68460

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.and, [5, 15]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩], 29⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15985091105 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_68460

theorem PEqualNP.Outside.L_meta_68460 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15985091105 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_68460.C0, PEqualNP.Outside.L_meta_68460.m0, PEqualNP.Outside.L_meta_68460.r0, by decide, PEqualNP.Outside.L_meta_68460.e0⟩
