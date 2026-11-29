import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_76139
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.and, [5, 16]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [1, 18]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.and, [0, 20]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.or, [9, 23]⟩, ⟨GateOp.or, [7, 24]⟩, ⟨GateOp.and, [22, 25]⟩, ⟨GateOp.or, [13, 26]⟩, ⟨GateOp.or, [21, 27]⟩, ⟨GateOp.or, [19, 28]⟩, ⟨GateOp.or, [17, 29]⟩], 30⟩
theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]
theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  decide
theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25752602895 (6 * i.val + j.val)) C0 := by
  decide +kernel
end PEqualNP.Outside.L_meta_76139
theorem PEqualNP.Outside.L_meta_76139 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25752602895 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76139.C0, PEqualNP.Outside.L_meta_76139.m0, PEqualNP.Outside.L_meta_76139.r0, by decide, PEqualNP.Outside.L_meta_76139.e0⟩
