import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61738

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [15, 16]⟩], 17⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5409889 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61738

theorem PEqualNP.Outside.L_meta_61738 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5409889 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61738.C0, PEqualNP.Outside.L_meta_61738.m0, PEqualNP.Outside.L_meta_61738.r0, by decide, PEqualNP.Outside.L_meta_61738.e0⟩
