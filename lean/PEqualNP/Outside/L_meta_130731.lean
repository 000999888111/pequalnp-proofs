import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130731

open PEqualNP.CircuitLowerBounds

-- A 19-gate circuit with one NOT gate found by a SAT search; the proof layout follows the
-- merged proof L-meta-74915 (same repository).
def C0 : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.or, [19, 22]⟩, ⟨GateOp.and, [0, 20]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.and, [21, 23]⟩, ⟨GateOp.or, [13, 24]⟩, ⟨GateOp.or, [26, 27]⟩, ⟨GateOp.and, [22, 25]⟩, ⟨GateOp.or, [28, 29]⟩], 30⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem n0 : PEqualNP.NotBracket.notCount C0 ≤ 1 := by decide

theorem s0 : C0.size ≤ 19 := by decide

theorem e0 : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1215018550 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_130731

open PEqualNP.Outside.L_meta_130731 in
theorem PEqualNP.Outside.L_meta_130731 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1215018550 (6 * i.val + j.val)) C) :=
  ⟨C0, m0, r0, n0, s0, e0⟩
