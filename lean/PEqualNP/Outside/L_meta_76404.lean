import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_76404
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.or, [10, 21]⟩, ⟨GateOp.and, [4, 22]⟩, ⟨GateOp.or, [14, 23]⟩, ⟨GateOp.or, [20, 24]⟩, ⟨GateOp.or, [19, 25]⟩, ⟨GateOp.or, [16, 26]⟩], 27⟩
theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]
theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  decide
theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68155826122 (6 * i.val + j.val)) C0 := by
  decide +kernel
end PEqualNP.Outside.L_meta_76404
theorem PEqualNP.Outside.L_meta_76404 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68155826122 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76404.C0, PEqualNP.Outside.L_meta_76404.m0, PEqualNP.Outside.L_meta_76404.r0, by decide, PEqualNP.Outside.L_meta_76404.e0⟩
