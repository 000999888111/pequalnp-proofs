import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61800

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [13, 14]⟩], 15⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3213345 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61800

theorem PEqualNP.Outside.L_meta_61800 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3213345 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61800.C0, PEqualNP.Outside.L_meta_61800.m0, PEqualNP.Outside.L_meta_61800.r0, by decide, PEqualNP.Outside.L_meta_61800.e0⟩
