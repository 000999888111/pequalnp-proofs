import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62288

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [7, 13]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [5, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7574625 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62288

theorem PEqualNP.Outside.L_meta_62288 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7574625 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62288.C0, PEqualNP.Outside.L_meta_62288.m0, PEqualNP.Outside.L_meta_62288.r0, by decide, PEqualNP.Outside.L_meta_62288.e0⟩
