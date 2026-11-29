import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62272

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [14, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572577 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62272

theorem PEqualNP.Outside.L_meta_62272 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572577 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62272.C0, PEqualNP.Outside.L_meta_62272.m0, PEqualNP.Outside.L_meta_62272.r0, by decide, PEqualNP.Outside.L_meta_62272.e0⟩
