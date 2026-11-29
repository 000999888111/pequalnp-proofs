import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_79960
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [6, 20]⟩, ⟨GateOp.or, [8, 21]⟩, ⟨GateOp.and, [0, 22]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [17, 24]⟩, ⟨GateOp.or, [5, 25]⟩, ⟨GateOp.or, [23, 26]⟩, ⟨GateOp.or, [15, 27]⟩], 28⟩
theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]
theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  decide
theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68619568727 (6 * i.val + j.val)) C0 := by
  decide +kernel
end PEqualNP.Outside.L_meta_79960
theorem PEqualNP.Outside.L_meta_79960 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68619568727 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79960.C0, PEqualNP.Outside.L_meta_79960.m0, PEqualNP.Outside.L_meta_79960.r0, by decide, PEqualNP.Outside.L_meta_79960.e0⟩
