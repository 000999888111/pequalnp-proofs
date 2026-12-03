import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_135830_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.or, [2, 18]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.not, [21]⟩, ⟨GateOp.and, [20, 19]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [22, 24]⟩, ⟨GateOp.or, [23, 25]⟩], 26⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem s0 : C0.size ≤ 15 := by decide

theorem e0 : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13850747026 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_135830_aux

open PEqualNP.Outside.L_meta_135830_aux in
theorem PEqualNP.Outside.L_meta_135830 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13850747026 (6 * i.val + j.val)) C)) :=
  ⟨C0, m0, r0, s0, e0⟩
