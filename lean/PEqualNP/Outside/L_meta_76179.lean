import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76179

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [18, 2]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.or, [22, 20]⟩, ⟨GateOp.and, [14, 4]⟩, ⟨GateOp.or, [24, 23]⟩, ⟨GateOp.and, [17, 11]⟩, ⟨GateOp.and, [25, 21]⟩, ⟨GateOp.or, [27, 26]⟩], 28⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29186124603 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_76179

theorem PEqualNP.Outside.L_meta_76179 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29186124603 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76179.C0, PEqualNP.Outside.L_meta_76179.m0, PEqualNP.Outside.L_meta_76179.r0, by decide, PEqualNP.Outside.L_meta_76179.e0⟩
