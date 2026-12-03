import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130767

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [16, 1]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [19, 4]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.and, [6, 17]⟩, ⟨GateOp.and, [8, 18]⟩, ⟨GateOp.and, [7, 20]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [25, 26]⟩, ⟨GateOp.or, [27, 28]⟩, ⟨GateOp.or, [30, 29]⟩], 31⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem n0 : PEqualNP.NotBracket.notCount C0 ≤ 1 := by decide

theorem s0 : C0.size ≤ 21 := by decide

theorem e0 : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4478826106 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_130767

open PEqualNP.Outside.L_meta_130767 in
theorem PEqualNP.Outside.L_meta_130767 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4478826106 (6 * i.val + j.val)) C)) :=
  ⟨C0, m0, r0, n0, s0, e0⟩
