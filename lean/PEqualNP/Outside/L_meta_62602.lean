import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62602

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [13, 17]⟩], 18⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669728 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62602

theorem PEqualNP.Outside.L_meta_62602 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669728 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62602.C0, PEqualNP.Outside.L_meta_62602.m0, PEqualNP.Outside.L_meta_62602.r0, by decide, PEqualNP.Outside.L_meta_62602.e0⟩
