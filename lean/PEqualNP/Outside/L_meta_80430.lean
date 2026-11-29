import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_80430
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [8, 18]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.and, [9, 20]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [4, 22]⟩, ⟨GateOp.and, [6, 23]⟩, ⟨GateOp.or, [17, 21]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.or, [14, 26]⟩, ⟨GateOp.or, [19, 27]⟩, ⟨GateOp.or, [10, 28]⟩], 29⟩
theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]
theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  decide
theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29290614366 (6 * i.val + j.val)) C0 := by
  decide +kernel
end PEqualNP.Outside.L_meta_80430
theorem PEqualNP.Outside.L_meta_80430 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29290614366 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80430.C0, PEqualNP.Outside.L_meta_80430.m0, PEqualNP.Outside.L_meta_80430.r0, by decide, PEqualNP.Outside.L_meta_80430.e0⟩
