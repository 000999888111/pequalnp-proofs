import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61798

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [12, 13]⟩], 15⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3212321 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61798

theorem PEqualNP.Outside.L_meta_61798 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3212321 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61798.C0, PEqualNP.Outside.L_meta_61798.m0, PEqualNP.Outside.L_meta_61798.r0, by decide, PEqualNP.Outside.L_meta_61798.e0⟩
