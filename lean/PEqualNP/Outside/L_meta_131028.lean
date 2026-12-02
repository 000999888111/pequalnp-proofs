import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131028

open PEqualNP.CircuitLowerBounds

/-- Wires 0 to 5 are the inputs; each gate reads earlier wires. Found by a SAT search of our own. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [4, 14]⟩,
    ⟨GateOp.or, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131028

open PEqualNP.Outside.L_meta_131028 in
theorem PEqualNP.Outside.L_meta_131028 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24190287181504736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨circ, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circ]
  · decide +kernel

