import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62582

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [16, 17]⟩], 18⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9668640 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62582

theorem PEqualNP.Outside.L_meta_62582 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9668640 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62582.C0, PEqualNP.Outside.L_meta_62582.m0, PEqualNP.Outside.L_meta_62582.r0, by decide, PEqualNP.Outside.L_meta_62582.e0⟩
