import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73929

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755683 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_73929

theorem PEqualNP.Outside.L_meta_73929 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755683 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73929.C0, PEqualNP.Outside.L_meta_73929.m0, PEqualNP.Outside.L_meta_73929.r0, by decide, PEqualNP.Outside.L_meta_73929.e0⟩
