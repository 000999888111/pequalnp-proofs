import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63038

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [13, 17]⟩], 18⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771008 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_63038

theorem PEqualNP.Outside.L_meta_63038 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771008 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63038.C0, PEqualNP.Outside.L_meta_63038.m0, PEqualNP.Outside.L_meta_63038.r0, by decide, PEqualNP.Outside.L_meta_63038.e0⟩
