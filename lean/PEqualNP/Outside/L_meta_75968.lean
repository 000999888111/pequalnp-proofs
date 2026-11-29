import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_75968
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.and, [0, 17]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [9, 19]⟩, ⟨GateOp.and, [3, 20]⟩, ⟨GateOp.or, [10, 19]⟩, ⟨GateOp.and, [1, 22]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [15, 23]⟩, ⟨GateOp.or, [18, 25]⟩, ⟨GateOp.or, [21, 26]⟩, ⟨GateOp.or, [24, 27]⟩, ⟨GateOp.or, [14, 28]⟩], 29⟩
theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]
theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  decide
theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37601691097 (6 * i.val + j.val)) C0 := by
  decide +kernel
end PEqualNP.Outside.L_meta_75968
theorem PEqualNP.Outside.L_meta_75968 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37601691097 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75968.C0, PEqualNP.Outside.L_meta_75968.m0, PEqualNP.Outside.L_meta_75968.r0, by decide, PEqualNP.Outside.L_meta_75968.e0⟩
