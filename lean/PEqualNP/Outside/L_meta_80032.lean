import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_80032
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.and, [5, 17]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [11, 19]⟩, ⟨GateOp.or, [10, 20]⟩, ⟨GateOp.and, [2, 21]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [1, 23]⟩, ⟨GateOp.and, [3, 20]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [22, 26]⟩, ⟨GateOp.or, [24, 27]⟩, ⟨GateOp.or, [18, 28]⟩, ⟨GateOp.or, [25, 29]⟩], 30⟩
theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]
theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  decide
theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15612730396 (6 * i.val + j.val)) C0 := by
  decide +kernel
end PEqualNP.Outside.L_meta_80032
theorem PEqualNP.Outside.L_meta_80032 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15612730396 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80032.C0, PEqualNP.Outside.L_meta_80032.m0, PEqualNP.Outside.L_meta_80032.r0, by decide, PEqualNP.Outside.L_meta_80032.e0⟩
