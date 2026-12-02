import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_130727

open PEqualNP.CircuitLowerBounds

-- A 20-gate circuit found by a SAT search; the proof layout follows L-meta-74915 (same repository).
def C0 : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.and, [17, 20]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [4, 22]⟩, ⟨GateOp.or, [0, 23]⟩, ⟨GateOp.not, [24]⟩, ⟨GateOp.or, [19, 25]⟩, ⟨GateOp.and, [10, 26]⟩, ⟨GateOp.or, [22, 27]⟩, ⟨GateOp.or, [21, 28]⟩], 29⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081037 (5 * i.val + j.val)) C0 := by
  decide +kernel

theorem s0 : C0.size ≤ 20 := by decide

end PEqualNP.Outside.L_meta_130727

open PEqualNP.Outside.L_meta_130727 in
theorem PEqualNP.Outside.L_meta_130727 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081037 (5 * i.val + j.val)) C) :=
  ⟨C0, m0, r0, s0, e0⟩
