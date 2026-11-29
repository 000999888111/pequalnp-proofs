import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62682

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [16, 17]⟩], 18⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673827 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62682

theorem PEqualNP.Outside.L_meta_62682 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673827 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62682.C0, PEqualNP.Outside.L_meta_62682.m0, PEqualNP.Outside.L_meta_62682.r0, by decide, PEqualNP.Outside.L_meta_62682.e0⟩
