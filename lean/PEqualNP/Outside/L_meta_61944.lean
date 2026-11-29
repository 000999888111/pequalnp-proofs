import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61944

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [14, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458368 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61944

theorem PEqualNP.Outside.L_meta_61944 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458368 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61944.C0, PEqualNP.Outside.L_meta_61944.m0, PEqualNP.Outside.L_meta_61944.r0, by decide, PEqualNP.Outside.L_meta_61944.e0⟩
