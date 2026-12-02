import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130743

open PEqualNP.CircuitLowerBounds

-- The 19-gate monotone circuit (no NOT gate) of the merged proof L-meta-69306 (same repository,
-- by foudres), reused here; the proof layout follows the merged proof L-meta-74915.
def C0 : Circuit := ⟨[⟨GateOp.or, [4, 1]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.or, [16, 3]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [20, 1]⟩, ⟨GateOp.or, [21, 2]⟩, ⟨GateOp.and, [22, 6]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [24, 8]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 25]⟩, ⟨GateOp.or, [29, 26]⟩], 30⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem n0 : PEqualNP.NotBracket.notCount C0 ≤ 1 := by decide

theorem s0 : C0.size ≤ 21 := by decide

theorem e0 : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2124036933 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_130743

open PEqualNP.Outside.L_meta_130743 in
theorem PEqualNP.Outside.L_meta_130743 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2124036933 (6 * i.val + j.val)) C) :=
  ⟨C0, m0, r0, n0, s0, e0⟩
