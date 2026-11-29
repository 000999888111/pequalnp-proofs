import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65220

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444963 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_65220

theorem PEqualNP.Outside.L_meta_65220 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444963 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65220.C0, PEqualNP.Outside.L_meta_65220.m0, PEqualNP.Outside.L_meta_65220.r0, by decide, PEqualNP.Outside.L_meta_65220.e0⟩
