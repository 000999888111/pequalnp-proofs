import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70477

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [4, 0]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.not, [18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096352 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_70477

theorem PEqualNP.Outside.L_meta_70477 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096352 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70477.C0, PEqualNP.Outside.L_meta_70477.m0, PEqualNP.Outside.L_meta_70477.r0, by decide, PEqualNP.Outside.L_meta_70477.e0⟩
