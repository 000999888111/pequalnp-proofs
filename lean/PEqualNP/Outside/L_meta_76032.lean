import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_76032
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [9, 18]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.and, [0, 21]⟩, ⟨GateOp.or, [11, 19]⟩, ⟨GateOp.and, [2, 23]⟩, ⟨GateOp.or, [22, 24]⟩, ⟨GateOp.or, [17, 25]⟩, ⟨GateOp.or, [20, 26]⟩, ⟨GateOp.or, [13, 27]⟩, ⟨GateOp.or, [14, 28]⟩], 29⟩
theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]
theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  decide
theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4808238260 (6 * i.val + j.val)) C0 := by
  decide +kernel
end PEqualNP.Outside.L_meta_76032
theorem PEqualNP.Outside.L_meta_76032 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4808238260 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76032.C0, PEqualNP.Outside.L_meta_76032.m0, PEqualNP.Outside.L_meta_76032.r0, by decide, PEqualNP.Outside.L_meta_76032.e0⟩
