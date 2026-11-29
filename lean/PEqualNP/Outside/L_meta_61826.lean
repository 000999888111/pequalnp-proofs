import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61826

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [10, 10]⟩, ⟨GateOp.or, [11, 11]⟩, ⟨GateOp.or, [0, 0]⟩, ⟨GateOp.or, [5, 6]⟩], 14⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247203 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61826

theorem PEqualNP.Outside.L_meta_61826 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247203 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61826.C0, PEqualNP.Outside.L_meta_61826.m0, PEqualNP.Outside.L_meta_61826.r0, by decide, PEqualNP.Outside.L_meta_61826.e0⟩
