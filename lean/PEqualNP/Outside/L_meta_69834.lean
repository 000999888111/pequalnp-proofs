import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69834

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.and, [12, 12]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [11, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_69834

theorem PEqualNP.Outside.L_meta_69834 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576707 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69834.C0, PEqualNP.Outside.L_meta_69834.m0,
    PEqualNP.Outside.L_meta_69834.r0, by decide, ?_⟩
  decide +kernel
