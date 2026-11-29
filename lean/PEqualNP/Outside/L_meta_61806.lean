import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61806

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [11, 13]⟩], 14⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3245088 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61806

theorem PEqualNP.Outside.L_meta_61806 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3245088 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61806.C0, PEqualNP.Outside.L_meta_61806.m0, PEqualNP.Outside.L_meta_61806.r0, by decide, PEqualNP.Outside.L_meta_61806.e0⟩
