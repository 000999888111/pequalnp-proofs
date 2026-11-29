import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_76233
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [7, 13]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [10, 18]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [6, 20]⟩, ⟨GateOp.or, [2, 18]⟩, ⟨GateOp.or, [1, 22]⟩, ⟨GateOp.and, [9, 23]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [17, 25]⟩, ⟨GateOp.or, [19, 26]⟩, ⟨GateOp.or, [21, 27]⟩, ⟨GateOp.or, [24, 28]⟩], 29⟩
theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]
theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  decide
theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34764270553 (6 * i.val + j.val)) C0 := by
  decide +kernel
end PEqualNP.Outside.L_meta_76233
theorem PEqualNP.Outside.L_meta_76233 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34764270553 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76233.C0, PEqualNP.Outside.L_meta_76233.m0, PEqualNP.Outside.L_meta_76233.r0, by decide, PEqualNP.Outside.L_meta_76233.e0⟩
