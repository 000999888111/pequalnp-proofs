import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120238

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [11, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430307 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_120238

theorem PEqualNP.Outside.L_meta_120238 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430307 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_120238.C0, PEqualNP.Outside.L_meta_120238.m0, PEqualNP.Outside.L_meta_120238.r0, by decide, PEqualNP.Outside.L_meta_120238.e0⟩
