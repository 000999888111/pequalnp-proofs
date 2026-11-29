import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61816

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [10, 13]⟩], 14⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247136 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61816

theorem PEqualNP.Outside.L_meta_61816 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247136 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61816.C0, PEqualNP.Outside.L_meta_61816.m0, PEqualNP.Outside.L_meta_61816.r0, by decide, PEqualNP.Outside.L_meta_61816.e0⟩
