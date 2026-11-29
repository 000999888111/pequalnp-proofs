import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_80116
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [8, 16]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [0, 19]⟩, ⟨GateOp.and, [7, 20]⟩, ⟨GateOp.or, [13, 21]⟩, ⟨GateOp.or, [15, 22]⟩, ⟨GateOp.or, [17, 23]⟩, ⟨GateOp.or, [18, 24]⟩, ⟨GateOp.or, [9, 25]⟩], 26⟩
theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]
theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  decide
theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8794013610 (6 * i.val + j.val)) C0 := by
  decide +kernel
end PEqualNP.Outside.L_meta_80116
theorem PEqualNP.Outside.L_meta_80116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8794013610 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80116.C0, PEqualNP.Outside.L_meta_80116.m0, PEqualNP.Outside.L_meta_80116.r0, by decide, PEqualNP.Outside.L_meta_80116.e0⟩
