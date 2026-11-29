import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61780

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [4, 6]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [12, 13]⟩], 14⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 2130977 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61780

theorem PEqualNP.Outside.L_meta_61780 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 2130977 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61780.C0, PEqualNP.Outside.L_meta_61780.m0, PEqualNP.Outside.L_meta_61780.r0, by decide, PEqualNP.Outside.L_meta_61780.e0⟩
