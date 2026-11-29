import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61752

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [13, 16]⟩], 17⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458464 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61752

theorem PEqualNP.Outside.L_meta_61752 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458464 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61752.C0, PEqualNP.Outside.L_meta_61752.m0, PEqualNP.Outside.L_meta_61752.r0, by decide, PEqualNP.Outside.L_meta_61752.e0⟩
