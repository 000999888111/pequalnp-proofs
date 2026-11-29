import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74697

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [14, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33554415 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74697

theorem PEqualNP.Outside.L_meta_74697 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33554415 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74697.C0, PEqualNP.Outside.L_meta_74697.m0, PEqualNP.Outside.L_meta_74697.r0, by decide, PEqualNP.Outside.L_meta_74697.e0⟩
