import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_76173
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.and, [6, 15]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.and, [9, 17]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [4, 17]⟩, ⟨GateOp.and, [10, 20]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [3, 22]⟩, ⟨GateOp.and, [11, 23]⟩, ⟨GateOp.or, [21, 24]⟩, ⟨GateOp.or, [16, 25]⟩, ⟨GateOp.or, [13, 26]⟩, ⟨GateOp.or, [18, 27]⟩, ⟨GateOp.or, [19, 28]⟩], 29⟩
theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]
theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  decide
theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63634267682 (6 * i.val + j.val)) C0 := by
  decide +kernel
end PEqualNP.Outside.L_meta_76173
theorem PEqualNP.Outside.L_meta_76173 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63634267682 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76173.C0, PEqualNP.Outside.L_meta_76173.m0, PEqualNP.Outside.L_meta_76173.r0, by decide, PEqualNP.Outside.L_meta_76173.e0⟩
