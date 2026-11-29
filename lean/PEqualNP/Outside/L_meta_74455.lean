import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_74455
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [4, 18]⟩], 19⟩
theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]
theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide
theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012963 (5 * i.val + j.val)) C0 := by
  decide +kernel
end PEqualNP.Outside.L_meta_74455
theorem PEqualNP.Outside.L_meta_74455 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012963 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74455.C0, PEqualNP.Outside.L_meta_74455.m0, PEqualNP.Outside.L_meta_74455.r0, by decide, PEqualNP.Outside.L_meta_74455.e0⟩
