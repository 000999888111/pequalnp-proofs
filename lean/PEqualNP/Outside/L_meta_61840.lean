import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61840

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [4, 5]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [14, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4293665 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61840

theorem PEqualNP.Outside.L_meta_61840 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4293665 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61840.C0, PEqualNP.Outside.L_meta_61840.m0, PEqualNP.Outside.L_meta_61840.r0, by decide, PEqualNP.Outside.L_meta_61840.e0⟩
