import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62312

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [7, 15]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [16, 17]⟩], 18⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576739 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62312

theorem PEqualNP.Outside.L_meta_62312 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576739 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62312.C0, PEqualNP.Outside.L_meta_62312.m0, PEqualNP.Outside.L_meta_62312.r0, by decide, PEqualNP.Outside.L_meta_62312.e0⟩
